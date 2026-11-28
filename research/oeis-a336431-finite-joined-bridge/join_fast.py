"""Exact C/Python replay of the finite CRT bank intersections."""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from time import perf_counter

from bank_join import base_arcs
from verify_residual_phase import PS, FILTER, FIRST, WHEEL, witness
from smooth_witness import smooth_indices


EXTRA=(41,43,47,53,59,61,67)
ALLOWED=tuple({n for n in range(p) if pow(40*n+9,(p-1)//2,p)!=1} for p in EXTRA)


@lru_cache(maxsize=160)
def arcs(l,u):
    a,b=base_arcs(l,u)
    return len(a),len(b),''.join(f'{x} {y}\n' for x,y in a+b)


def source(lo,hi,h):
    if not 0<=h<=24:raise ValueError('unsupported scale')
    levels=[]
    for t in range(12):
        f=5**t;s=f.bit_length()-1
        if f*f>2**(2*s+1):s+=1
        if s>h:break
        d=2**(h-s)*f
        nz,no,txt=arcs(lo*2**s//f,(hi*2**s+f-1)//f)
        levels.append(f'{d} {nz} {no}\n'+txt)
    return (f'{h} {len(levels)-1}\n'+''.join(levels)).encode('ascii'),len(levels)-1


def stripe(l,u,h,exe):
    req,depth=source(l,u,h)
    call=subprocess.run([exe],input=req,capture_output=True)
    if call.returncode==12:raise OverflowError('line count')
    call.check_returncode();lines=call.stdout.splitlines()
    if lines[-1]!=b'complete':raise RuntimeError('incomplete C run')
    cnt=[int(row.split()[1]) for row in lines[:depth+1]]
    if len(lines)!=depth+2+cnt[-1]:raise RuntimeError('wrong interval count')
    d=2**h;odd=625*5**depth;P=(2**19)*d*odd;M=P//2
    lo=max(10**10+1,(5*(l*d)**2+1)//2);upper=5*(u*d)**2//2
    work=0; supplied={};missing=[];ns=set()
    i3=pow(M,-1,3)
    phase_hash=sha256()
    for row in lines[depth+1:-1]:
        a,b,c=map(int,row.split());phase_hash.update(row+b'\n')
        if not (0<=a<=b<P and 0<=c-b<=c-a<P and (5*c-3)%((2**19)*d)==0):raise ValueError('invalid output interval')
        res=(c*((odd+1)//2))%odd
        for z in range(a+(res-a)%odd,b+1,odd):
            g=z*(5*z-3)//2
            n0=lo+(g-lo)%M; n0+=M*((2-n0)*i3%3); step=3*M
            work+=max(0,(upper-n0)//step+1)
            if work>1000000:raise OverflowError('residue count')
            for n in range(n0,upper+1,step):
                if (FIRST[n%WHEEL] and all(n%p in flag for p,flag in zip(PS[5:],FILTER[5:])) and
                        all(n%p in flag for p,flag in zip(EXTRA,ALLOWED))):ns.add(n)
    for n in sorted(ns):
        ks=sorted(smooth_indices(n,2))
        if len(ks)<2:missing.append(n)
        else:
            if ks[0]==ks[1] or not witness(n,ks[0]) or not witness(n,ks[1]):raise ValueError('invalid witness')
            supplied[n]=ks
    return {'l':l,'u':u,'levels':cnt,'tested':work,'hits':supplied,'missing':missing,'phase_sha256':phase_hash.hexdigest()}


def adaptive(lo,hi,h,exe):
    try:return [stripe(lo,hi,h,exe)]
    except OverflowError:
        if hi-lo==1:raise
        mid=(lo+hi)//2
        return adaptive(lo,mid,h,exe)+adaptive(mid,hi,h,exe)


def main():
    p=argparse.ArgumentParser();p.add_argument('--dir',type=Path,required=True);p.add_argument('--binary',type=Path,required=True)
    p.add_argument('--powers',type=int,nargs='+',default=list(range(13,22)))
    p.add_argument('--low',type=int,default=62500);p.add_argument('--high',type=int,default=125000);p.add_argument('--width',type=int,default=250)
    a=p.parse_args();a.dir.mkdir(exist_ok=True,parents=True);t=perf_counter();done=0
    for l in range(a.low,a.high,a.width):
        u=min(l+a.width,a.high)
        for h in a.powers:
            file=a.dir/f'{l}-{u}-h{h}.json'
            if not file.exists():
                rows=adaptive(l,u,h,a.binary.resolve());result={'h':h,'l':l,'u':u,'bands':rows}
                tmp=file.with_suffix('.tmp');tmp.write_text(json.dumps(result,separators=(',',':'))+'\n',encoding='utf8');tmp.replace(file)
                if any(x['missing'] for x in rows):print('CHECK EXTRA WITNESSES',file,flush=True)
            done+=1
        if (l-a.low)%1000==0 or u==a.high:print(u,done,round(perf_counter()-t,1),flush=True)


if __name__=='__main__':main()
