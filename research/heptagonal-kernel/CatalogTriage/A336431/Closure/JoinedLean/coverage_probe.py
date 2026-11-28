"""Measure constructive coverage of the complement of the published depth holes.

Each selected symbol identifies a modulus, a side of its annulus, and either the
latest possible center or the preceding one. Nothing about unused intervals
has to be trusted. Run with two normalized endpoints as arguments.
"""
from math import isqrt
from pathlib import Path
import json
import struct
import subprocess
import sys

MASTER = 327680000
HERE = Path(__file__).resolve().parent


def certified_sides(lo, hi):
    for e in range(5, 19):
        for f in range(5):
            q = 2**e * 5**f
            cap = (2**(e+1)-1) * ((5**(f+1)-1)//4) + 1
            delta = 5*hi*hi - 2*q*cap
            inner = 0 if delta <= 0 else isqrt((delta-1)//5)+2
            if inner > lo-1:
                continue
            if inner == 0:
                yield e, f, inner, False, (2*q, -lo+1, lo-1)
            else:
                yield e, f, inner, True, (2*q, -lo+1, -inner)
                yield e, f, inner, False, (2*q, inner, lo-1)


def arc_rows(lo, hi):
    for _, _, _, _, side in certified_sides(lo,hi):
        yield side


def holes(lo, hi):
    if not (HERE.parent/'bank_arcs.exe').is_file() or sys.platform != 'win32':
        sys.path.insert(0, str(HERE.parent))
        from verify_residual_phase import layers
        return layers(lo, hi)
    process = subprocess.run([HERE.parent/'bank_arcs.exe'], input=f'{lo} {hi}\n',
                             capture_output=True, text=True, check=True)
    result = [[], []]
    layer = None
    for line in process.stdout.splitlines():
        if line.startswith('layer '):
            layer = int(line.split()[1])
        elif line != 'complete':
            result[layer].append(tuple(map(int, line.split())))
    return result


def cover_component(k, lo, hi, rows, tape):
    count = 0
    x = lo
    while x < hi:
        # Only two centers from each side need to be considered. All earlier
        # copies have smaller right endpoint and cannot improve the best two.
        best = {}
        for idx, (step, a, b) in enumerate(rows):
            j = (x-a)//step
            for shift in range(k):
                c = step*(j-shift)
                end = c+b
                if end > x and end > best.get(c, (x,))[0]:
                    best[c] = end, idx, shift
        if len(best) < k:
            raise ValueError(('uncovered', k, lo, hi, x))
        keep = sorted(best.items(), key=lambda item: item[1][0], reverse=True)[:k]
        old = x
        x = min(hi, keep[-1][1][0])
        for c, (_, idx, shift) in keep:
            step, a, b = rows[idx]
            check_c = (((old-a)//step)-shift)*step
            assert check_c == c and c+a <= old < x <= c+b
            tape.append(2*idx+shift)
        count += 1
    return count


def replay(data):
    """Replay exactly the claimed number of interval steps with no search."""
    magic,lo,hi = struct.unpack_from('<4sII',data)
    assert magic==b'DEP1'
    rows=list(arc_rows(lo,hi))
    assert len(rows)<=128
    pos=12
    gaps=[[],[]]
    for k in (1,2):
        x=0
        while x<MASTER:
            stop,count=struct.unpack_from('<II',data,pos)
            pos+=8
            assert x<stop<=MASTER
            if count==0:
                gaps[k-1].append((x,stop))
            else:
                for _ in range(count):
                    centers=[]
                    edge=stop
                    for code in data[pos:pos+k]:
                        step,left,right=rows[code//2]
                        center=step*((x-left)//step-(code%2))
                        assert center+left<=x
                        centers.append(center)
                        edge=min(edge,center+right)
                    pos+=k
                    assert len(set(centers))==k and x<edge
                    x=edge
                assert x==stop
            x=stop
    assert pos==len(data)
    return gaps


def probe(lo, hi, output=None):
    rows = list(arc_rows(lo, hi))
    answer = []
    all_gaps=holes(lo,hi)
    data=bytearray(struct.pack('<4sII',b'DEP1',lo,hi))
    for k, gaps in enumerate(all_gaps, 1):
        lengths = []
        x = 0
        for a, b in gaps + [(MASTER, MASTER)]:
            if x < a:
                tape=bytearray()
                count=cover_component(k,x,a,rows,tape)
                data.extend(struct.pack('<II',a,count))
                data.extend(tape)
                lengths.append(count)
            if a<b:
                data.extend(struct.pack('<II',b,0))
            x = b
        answer.append(dict(depth=k, hole_count=len(gaps), components=len(lengths),
                           checks=sum(lengths), worst=max(lengths, default=0)))
    assert replay(data)==all_gaps
    if output is not None:
        Path(output).write_bytes(data)
    return dict(band=[lo, hi], active_sides=len(rows), bytes=len(data), result=answer)


if __name__ == '__main__':
    print(json.dumps(probe(int(sys.argv[1]),int(sys.argv[2]),
                           sys.argv[3] if len(sys.argv)==4 else None)))
