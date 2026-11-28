"""Find portions of the published finite bridge needing no CRT joining at all."""
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
BASE=HERE.parent


def intervals(bounds):
    inputs=''.join(f'{a} {b}\n' for a,b in bounds)
    raw=subprocess.check_output([BASE/'bank_arcs.exe'],input=inputs.encode('ascii')).splitlines()
    ok=[]
    current=0
    mode=None
    count=0
    for row in raw:
        if row==b'layer 0':
            mode=0
            count=0
        elif row==b'layer 1':
            mode=1
        elif row==b'complete':
            if count==0:
                ok.append(bounds[current])
            current+=1
        elif mode==0:
            count+=1
    assert current==len(bounds)
    return ok


def merged(arcs):
    out=[]
    for l,r in sorted(arcs):
        if out and l<=out[-1][1]:
            out[-1]=(out[-1][0],max(out[-1][1],r))
        else:
            out.append((l,r))
    return out


def dilated(free,limit):
    pieces=[]
    b=1
    while free and b*free[0][0]<=limit:
        d=b
        while d*free[0][0]<=limit:
            pieces.extend((d*l,min(limit,d*r)) for l,r in free if d*l<=limit)
            d*=2
        b*=5
    return merged(pieces)


def source_ranges():
    pairs=set()
    bases={(l,l+250,21) for l in range(62500,125000,250)}
    for entry in (BASE/'FastJoin').glob('*.json'):
        row=json.loads(entry.read_bytes())
        for band in row['bands']:
            bases.add((band['l'],band['u'],row['h']))
    for l,u,h in bases:
        for j in range(12):
            q=5**j
            v=q.bit_length()-1
            e=v+int(q*q>2**(2*v+1))
            if e>h:
                break
            pairs.add((l*2**e//q,(u*2**e+q-1)//q))
    return sorted(pairs)


def main(all_sources):
    ranges=[(l,l+250) for l in range(62500,125000,250)]
    source=source_ranges() if all_sources else ranges
    free=[]
    for i in range(0,len(source),50):
        free.extend(intervals(source[i:i+50]))
    spans=dilated(free,125000*2**21)
    gap=list(merged(free))
    current=62500
    missed=[]
    for l,r in spans:
        if l>current:
            missed.append((current,l))
        current=max(current,r)
    if current<125000*2**21:
        missed.append((current,125000*2**21))
    full_by_h=[]
    for h in range(22):
        d=2**h
        full=sum(any(x<=d*l and d*u<=y for x,y in spans) for l,u in ranges)
        full_by_h.append(full)
    out=dict(source_count=len(source),base_count=len(free),base_merged=gap,
             fully_covered_nominal_bands=sum(full_by_h),
             per_octave=full_by_h,uncovered_radii=len(missed),highest_gap=missed[-1] if missed else None)
    target='holefree-all.json' if all_sources else 'holefree-summary.json'
    (HERE/target).write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    if all_sources:
        (HERE/'holefree-bank-list.json').write_text(json.dumps(free,separators=(',',':'))+'\n',
                                                  encoding='utf-8')
    print(json.dumps(out))


if __name__=='__main__':
    main('--all' in sys.argv)
