"""Prepare positive witness codes in C and certify them with the Python decoder."""
import argparse
from ctypes import CDLL, POINTER, c_int, c_ubyte
from hashlib import sha256
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from time import monotonic

from coverage_probe import MASTER, arc_rows, holes, replay
from holefree import source_ranges

HERE=Path(__file__).resolve().parent


def selector():
    src=HERE/'depth_picks.c'
    dll=HERE/('depth_picks.dll' if sys.platform=='win32' else 'depth_picks.so')
    if not dll.exists() or dll.stat().st_mtime < src.stat().st_mtime:
        cc=shutil.which('cc') or shutil.which('clang')
        if cc is None:
            tool=HERE.parents[3]/'lean-tools'/'lean-4.33.1-windows'
            cmd=[str(tool/'bin'/'clang.exe'),f'--sysroot={tool}',f'-L{tool}/lib','-fuse-ld=lld']
        else:
            cmd=[cc]
        subprocess.run(cmd+['-O3','-std=c11','-shared','-fPIC',str(src),'-o',str(dll)],check=True)
    return CDLL(str(dll))


def write_tape(library,lo,hi,depths=None):
    collect=library.cover_component
    collect.argtypes=(c_int,c_int,c_int,c_int,POINTER(c_int),POINTER(c_ubyte),c_int)
    collect.restype=c_int
    rows=list(arc_rows(lo,hi))
    assert 0<len(rows)<=128
    flat=(c_int*(3*len(rows)))(*(v for row in rows for v in row))
    if depths is None:depths=holes(lo,hi)
    out=bytearray(struct.pack('<4sII',b'DEP1',lo,hi))
    buf=(c_ubyte*(1<<16))()
    for k,spans in enumerate(depths,1):
        x=0
        for l,r in [*spans,(MASTER,MASTER)]:
            assert x<=l<=r<=MASTER
            if x<l:
                while True:
                    size=collect(k,x,l,len(rows),flat,buf,len(buf))
                    if size!=-2: break
                    buf=(c_ubyte*(2*len(buf)))()
                if size<=0 or size%k: raise ValueError((lo,hi,k,x,l,size))
                out.extend(struct.pack('<II',l,size//k))
                out.extend(memoryview(buf).cast('B')[:size])
            if l<r: out.extend(struct.pack('<II',r,0))
            x=r
    assert replay(out)==depths
    return out


def main(args):
    lib=selector()
    if args.plan:
        obj=json.loads(args.plan.read_bytes())
        targets=[tuple(x) for x in obj.get('unique',obj.get('paired_tables',[]))]
        if not targets: raise ValueError('no normalized tables in plan')
    else:
        targets=source_ranges() if args.all else [(args.lo,args.hi)]
    if args.limit: targets=targets[:args.limit]
    args.output.mkdir(parents=True,exist_ok=True)
    start=monotonic()
    entries={}
    for l,u in targets:
        path=args.output/f'{l}-{u}.packed'
        if path.exists():
            data=path.read_bytes()
            assert struct.unpack_from('<4sII',data)==(b'DEP1',l,u)
            assert replay(data)==holes(l,u)
        else:
            data=write_tape(lib,l,u)
            tmp=path.with_suffix('.tmp')
            tmp.write_bytes(data)
            tmp.replace(path)
        entries[path.name]=sha256(data).hexdigest()
        if len(entries)%100==0: print(len(entries),round(monotonic()-start,1),flush=True)
    name=(args.plan.stem+'-manifest.json' if args.plan else
          'complete.json' if args.all and not args.limit else 'sample.json')
    (args.output/name).write_text(json.dumps(entries,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(count=len(entries),seconds=round(monotonic()-start,2))),flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lo',type=int,default=62500)
    ap.add_argument('--hi',type=int,default=62750)
    ap.add_argument('--all',action='store_true')
    ap.add_argument('--plan',type=Path)
    ap.add_argument('--limit',type=int)
    ap.add_argument('--output',type=Path,default=HERE/'Tapes')
    main(ap.parse_args())
