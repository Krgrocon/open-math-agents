from math import ceil, floor, log2, sqrt
import numpy as np
def probe(g,B,y,eps=0):
 a=np.arange(4*g,dtype=np.int64)
 for b in range(B+1):
    q=3**b
    if b:
        a=np.concatenate([a+j*4*g*(q//3) for j in range(3)])
    for e in range(-ceil(log2(q))-5,2):
        m=2.**e*q
        if m>4: continue
        # The full r-cell must fit within one closed safety interval.
        low=sqrt(max(0,(y+eps)**2-2/3*(3-1/q)*m*m))
        hi=y-eps
        period=2*m*g
        d=(hi*g-a)%period
        a=a[(d<1) | (d>(hi-low)*g)]
    r=np.zeros(4*g,dtype=bool)
    r[a%(4*g)]=1
    j=(8*g//3-np.arange(4*g))%(4*g)
    bad=np.flatnonzero(r & (r[j]|r[(j-1)%(4*g)]))
    if not len(bad): return b,0,[]
    # remove phases where both branches cannot survive even at this stage
    mask=np.zeros(4*g,dtype=bool)
    mask[bad]=True
    a=a[mask[a%(4*g)]]
 return B,len(bad),list(bad[:8]/g)
if __name__=='__main__':
 import sys
 g=3*2**int(sys.argv[1]); B=int(sys.argv[2]); y=float(sys.argv[3]); eps=float(sys.argv[4])
 print(g,B,y,eps,probe(g,B,y,eps))
