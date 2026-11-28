from math import ceil, floor, log2, sqrt
import numpy as np

def survivors(y, depth, grid, pad=5):
    positions = np.arange(4*grid, dtype=float)/grid
    alive = np.ones(4*grid, dtype=bool)
    for b in range(depth+1):
        q=3**b
        if b:
            positions=np.concatenate([positions+i*4*(q//3) for i in range(3)])
            alive=np.tile(alive,3)
        for e in range(-ceil(log2(q))-pad,2):
            m=2.**e*q
            width=y-sqrt(max(0,y*y-2/3*(3-1/q)*m*m))
            alive &= ((y-positions)%(2*m) > width)
        if not alive.any(): break
    return alive.reshape(-1,4*grid).any(axis=0)

if __name__=='__main__':
 import sys
 B=int(sys.argv[1]); g=int(sys.argv[2]); samples=int(sys.argv[3])
 best={1:[],2:[]}
 for index in range(samples+1):
    y=1+index/samples
    a=survivors(y,B,g)
    for h in (1,2):
      idx=round(4*h*g/3)-np.arange(4*g)
      count=(a & a[idx%(4*g)]).sum()
      best[h].append((count,y,a.sum()))
 for h in (1,2): print(h, sorted(best[h])[:12])
