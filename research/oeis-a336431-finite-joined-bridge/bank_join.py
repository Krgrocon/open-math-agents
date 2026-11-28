"""Intersect exact opposite-root line segments across several differently scaled banks."""
from bisect import bisect_left,bisect_right
from functools import lru_cache
from math import isqrt
from time import perf_counter
import argparse
import json
from pathlib import Path

from verify_residual_phase import layers, P0, T0, ODD, PS, witness
from smooth_witness import smooth_indices


def merge(arcs):
    out=[]
    for a,b in sorted(arcs):
        if a>b:continue
        if out and a<=out[-1][1]+1:out[-1]=(out[-1][0],max(b,out[-1][1]))
        else:out.append((a,b))
    return out


def meet(a,b):
    out=[];i=j=0
    while i<len(a) and j<len(b):
        l=max(a[i][0],b[j][0]);r=min(a[i][1],b[j][1]);
        if l<=r:out.append((l,r))
        if a[i][1]<b[j][1]:i+=1
        else:j+=1
    return out


def index(arcs,s):
    return ([s*l for l,r in arcs],[s*r for l,r in arcs])


def cuts(l,r,period,arcs):
    left,right=arcs;out=[]
    for j in range(l//period,r//period+1):
        offset=j*period; a=l-offset;b=r-offset
        pos=bisect_left(right,a);end=bisect_right(left,b)
        for k in range(pos,end):out.append((max(a,left[k])+offset,min(b,right[k])+offset))
    return out


@lru_cache(maxsize=128)
def base_arcs(l,r):return layers(l,r)


def banks(lo,hi,h,depth):
    scale=2**h;result=[];five=1
    for t in range(1,depth+1):
        five*=5
        # Choose the nearest power of two to 5^t on a logarithmic scale.
        s2=five.bit_length()-1
        if five**2>2**(2*s2+1):s2+=1
        if s2>h:break
        norm_l=lo*2**s2//five
        norm_h=(hi*2**s2+five-1)//five
        dilate=scale*five//2**s2
        a,b=base_arcs(norm_l,norm_h)
        result.append((dilate*P0,index(a,dilate),index(b,dilate)))
    return result


def first_segments(lo,hi,h):
    scale=2**h;T=T0*scale;P=P0*scale;t=3*pow(5,-1,T)%T
    zero,one=base_arcs(lo,hi); ls,rs=index(one,scale)
    for a,b in zero:
        l,r=scale*a,min(P-1,scale*b)
        for c in range(t+T*((l-t+T-1)//T),r+P,T):
            for j in range(bisect_left(rs,c-r),bisect_right(ls,c-l)):
                start=max(l,c-min(P-1,rs[j]));stop=min(r,c-ls[j]);
                if start<=stop and start+(c*((ODD+1)//2)-start)%ODD<=stop:
                    yield start,stop,c


def extend(l,r,c,P,odd,bank):
    period,zero,one=bank
    xs=[];ys=[]
    for i in range(5):
        shift=i*P
        x1=[(a-shift,b-shift) for a,b in cuts(l+shift,r+shift,period,one)]
        if x1:
            x0=[(a-shift,b-shift) for a,b in cuts(l+shift,r+shift,period,zero)]
            xs.append((i,x0,x1))
        axis=c+shift
        y1=[(axis-b,axis-a) for a,b in reversed(cuts(axis-r,axis-l,period,one))]
        if y1:
            y0=[(axis-b,axis-a) for a,b in reversed(cuts(axis-r,axis-l,period,zero))]
            ys.append((i,y0,y1))
    new_odd=5*odd
    for i,x0,x1 in xs:
        shift=i*P
        for j,y0,y1 in ys:
            newc=c+(i+j)*P
            residue=newc*((new_odd+1)//2)%new_odd
            for a,b in merge(meet(x0,y1)+meet(x1,y0)):
                a+=shift;b+=shift
                if a+(residue-a)%new_odd<=b:yield a,b,newc


def combined(lo,hi,h,depth,limit=160000):
    P=P0*2**h;odd=ODD
    starts=list(first_segments(lo,hi,h));counts=[len(starts)]
    for bank in banks(lo,hi,h,depth):
        next_rows=[]
        for l,r,c in starts:
            next_rows.extend(extend(l,r,c,P,odd,bank))
            if len(next_rows)>limit: raise OverflowError((lo,hi,h,'segment budget'))
        starts=next_rows
        counts.append(len(starts));P*=5;odd*=5
        if not starts:break
    return starts,P,odd,counts


def candidates(lo,hi,h,depth,cap=100000000):
    cells,P,odd,count=combined(lo,hi,h,depth)
    scale=2**h;M=P//2
    lower=max(10**10+1,(5*(lo*scale)**2+1)//2);upper=5*(hi*scale)**2//2
    nset=set();work=0
    for a,b,c in cells:
        residue=c*((odd+1)//2)%odd
        for z in range(a+(residue-a)%odd,b+1,odd):
            g=z*(5*z-3)//2
            n0=lower+(g-lower)%M
            step=M
            n0+=step*((2-n0)*pow(step,-1,3)%3);step*=3
            work+=max(0,(upper-n0)//step+1)
            if work>cap:raise OverflowError((lo,h,count,'candidate scan bound exceeded'))
            for n in range(n0,upper+1,step):
                if all(pow(40*n+9,(p-1)//2,p)==p-1 for p in PS[1:]) and all(pow(40*n+9,(p-1)//2,p)!=1 for p in (41,43,47,53,59,61,67)):
                    nset.add(n)
    return count,nset,work


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('h',type=int);ap.add_argument('lo',type=int);ap.add_argument('hi',type=int)
    ap.add_argument('--depth',type=int,default=5);ap.add_argument('--search',action='store_true');a=ap.parse_args();t=perf_counter()
    if a.search:
        cnt,ns,work=candidates(a.lo,a.hi,a.h,a.depth);print(cnt,len(ns),work)
        print('missing', [n for n in sorted(ns) if len(smooth_indices(n))<2][:10])
    else:print(combined(a.lo,a.hi,a.h,a.depth)[-1])
    print(round(perf_counter()-t,3))
