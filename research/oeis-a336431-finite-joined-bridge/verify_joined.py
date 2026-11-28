"""Replay the complete finite heptagonal bridge from an empty working directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify_residual_phase import witness


HERE=Path(__file__).resolve().parent


def summarize(folder):
    counts=[];digest=sha256();all_hits={};leaves=0;maximum=0
    for h in range(22):
        seen=set();pieces=0;tested=0
        for l in range(62500,125000,250):
            u=l+250;data=json.loads((folder/f'{l}-{u}-h{h}.json').read_bytes())
            if (data['l'],data['u'],data['h'])!=(l,u,h):raise ValueError('wrong band')
            end=l
            for b in data['bands']:
                if b['l']!=end or not end<b['u']<=u or b['missing']:raise ValueError(('incomplete band',h,l))
                end=b['u'];pieces+=1;tested+=b['tested'];maximum=max(maximum,max(b['levels']))
                lower=(5*(2**h*b['l'])**2+1)//2;upper=5*(2**h*b['u'])**2//2
                for key,k in b['hits'].items():
                    n=int(key)
                    if not max(lower,10**10+1)<=n<=upper or len(k)!=2 or k[0]==k[1] or not all(witness(n,x) for x in k):
                        raise ValueError(('bad index',n,k))
                    if n in all_hits and all_hits[n]!=k:raise ValueError(('different witnesses',n))
                    all_hits[n]=k;seen.add(n)
                digest.update(f'{h} {b["l"]} {b["u"]} {b["phase_sha256"]}\n'.encode('ascii'))
            if end!=u:raise ValueError('open radial interval')
        leaves+=pieces
        counts.append({'h':h,'first':max(10**10+1,5*(62500*2**h)**2//2),'last':5*(125000*2**h)**2//2,
                       'pieces':pieces,'progression_integers':tested,'residuals':len(seen)})
    if any(x['first']>y['last']+1 for y,x in zip(counts,counts[1:])):raise ValueError('octave gap')
    return {'first':counts[0]['first'],'last':counts[-1]['last'],'nominal_bands':5500,'checked_bands':leaves,
            'peak_segments':maximum,'depth_trace_sha256':digest.hexdigest(),'residual_count':len(all_hits),
            'residual_witnesses':{str(n):all_hits[n] for n in sorted(all_hits)},'octaves':counts}


def build(file,output):
    cc=os.environ.get('CC') or shutil.which('cc') or shutil.which('clang') or shutil.which('gcc')
    flags=[]
    if os.name=='nt' and os.environ.get('A373421_LEAN_TOOLCHAIN'):
        tool=Path(os.environ['A373421_LEAN_TOOLCHAIN']);cc=tool/'bin/clang.exe'
        flags=[f'--sysroot={tool}',f'-I{tool}/include/clang',f'-L{tool}/lib','-fuse-ld=lld','-DLEAN_CLANG_NO_CRT_HEADERS']
    if not cc:raise RuntimeError('a GCC- or Clang-compatible C11 compiler with unsigned 128-bit integers is required')
    subprocess.run([cc,*flags,'-O3','-std=c11','-Wall','-Wextra','-Werror',HERE/file,'-o',output],check=True)


def main():
    p=argparse.ArgumentParser();p.add_argument('--reference',action='store_true');p.add_argument('--initial',action='store_true')
    a=p.parse_args()
    for path in ('PrimeBridge10/verify.py','PrimeBridge7/verify.py'):
        subprocess.run([sys.executable,HERE/path],check=True)
    if a.initial:subprocess.run([sys.executable,HERE/'PrimeBridge10/finite/heptagonal_replay.py'],check=True)
    with TemporaryDirectory() as scratch:
        root=Path(scratch);suffix='.exe' if os.name=='nt' else '';solver=root/('join'+suffix);arc=root/('arcs'+suffix)
        dest=root/'bands';build('join_exact.c',solver);build('bank_arcs.c',arc)
        subprocess.run([sys.executable,HERE/'join_fast.py','--dir',dest,'--binary',solver,'--powers',*map(str,range(22))],check=True)
        actual=summarize(dest);expected=json.loads((HERE/'joined-result.json').read_bytes())
        if actual!=expected:raise ValueError('finite result differs from the published report')
        subprocess.run([sys.executable,HERE/'audit_join_arcs.py','--binary',arc,'--joins',dest,'--record',root/'arc.json'],check=True)
        audit=json.loads((root/'arc.json').read_bytes());replay=json.loads((HERE/'join-arc-audit.json').read_bytes())
        if [audit[k] for k in ('hash','unique_normalized_bands')]!=[replay[k] for k in ('hash','unique_normalized_bands')]:
            raise ValueError('valuation-class arc replay differs')
        if a.reference:
            other=root/'reference';subprocess.run([sys.executable,HERE/'join_range.py','--dir',other,'--powers',*map(str,range(22))],check=True)
            for h in range(22):
                for l in range(62500,125000,250):
                    data=json.loads((other/f'{l}-{l+250}-h{h}.json').read_bytes());end=l
                    for row in data['bands']:
                        if row['l']!=end or row['missing']:raise ValueError('incomplete pure-Python replay')
                        end=row['u']
                    if end!=l+250:raise ValueError('incomplete coverage')
        print(json.dumps({k:actual[k] for k in ('first','last','checked_bands','residual_count','depth_trace_sha256')},indent=2))


if __name__=='__main__':main()
