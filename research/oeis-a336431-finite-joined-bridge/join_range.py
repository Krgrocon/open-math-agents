"""Close each of the nine finite octaves separating the two certified bounds."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter

from bank_join import candidates, base_arcs
from verify_residual_phase import witness
from smooth_witness import smooth_indices


def run_band(l,u,h):
    try:
        counts,ns,work=candidates(l,u,h,22,cap=750000)
    except OverflowError:
        if u-l==1:raise
        mid=(l+u)//2
        return run_band(l,mid,h)+run_band(mid,u,h)
    hits={};missing=[]
    for n in sorted(ns):
        k=sorted(smooth_indices(n,2))
        if len(k)<2:missing.append(n)
        else:
            assert k[0]!=k[1] and witness(n,k[0]) and witness(n,k[1]);hits[n]=k
    return [{'l':l,'u':u,'cells':counts,'tested':work,'hits':hits,'missing':missing}]


def main():
    a=argparse.ArgumentParser();a.add_argument('--powers',nargs='+',type=int,default=list(range(13,22)))
    a.add_argument('--low',type=int,default=62500);a.add_argument('--high',type=int,default=125000)
    a.add_argument('--width',type=int,default=250);a.add_argument('--dir',type=Path,required=True);args=a.parse_args()
    args.dir.mkdir(parents=True,exist_ok=True);start=perf_counter();done=0
    for l in range(args.low,args.high,args.width):
        u=min(l+args.width,args.high)
        for h in args.powers:
            dest=args.dir/f'{l}-{u}-h{h}.json'
            if not dest.exists():
                rows=run_band(l,u,h)
                data={'h':h,'l':l,'u':u,'bands':rows}
                temp=dest.with_suffix('.tmp');temp.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8');temp.replace(dest)
                if any(x['missing'] for x in rows): print('CHECK EXTRA WITNESSES',dest,flush=True)
            done+=1
        if (l-args.low)%1000==0 or u==args.high:print(u,done,round(perf_counter()-start,1),flush=True)


if __name__=='__main__':main()
