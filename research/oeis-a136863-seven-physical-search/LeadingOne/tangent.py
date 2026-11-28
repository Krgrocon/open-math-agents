"""Check the low 1071 tail using exact integer multiplication and its first bad digit."""
from collections import Counter
import json
from pathlib import Path

ALLOWED=set('0147')


def bad(n):
    return next((i for i,ch in enumerate(str(n)[::-1]) if ch not in ALLOWED),None)


def main():
    counts=Counter();max_bad=0;ok=[]
    def dfs(n,last,count):
        nonlocal max_bad
        counts[count]+=1
        p=bad(2142*n)
        if p is None:
            assert count==4
            ok.append(n)
            return
        max_bad=max(max_bad,p)
        if count<4:
            for e in range(last+1,p+1):
                for d in [1,4,7]:dfs(n+d*10**e,e,count+1)
    for d in [1,4,7]:dfs(d,0,1)
    assert ok==[47017]
    assert 47017**2%10==9
    roots=[]; suffix_counts=Counter()
    def enumerate_one(n,last,count):
        suffix_counts[count]+=1
        p=bad(n*n)
        if p is None:
            roots.append(n)
            assert n==1071
            p=8
        if count<7:
            for e in range(last+1,p+1):
                for d in [1,4,7]:
                    v=n+d*10**e
                    if v*v%10**(e+1)//10**e in (0,1,4,7):
                        enumerate_one(v,e,count+1)
    enumerate_one(71,1,2)
    assert roots==[1071]
    print(json.dumps(dict(nodes=dict(counts),maximum_first_forbidden=max_bad,admissible=ok,
        a1_prefixes=dict(suffix_counts),a1_solutions=roots)))


if __name__=='__main__':main()
