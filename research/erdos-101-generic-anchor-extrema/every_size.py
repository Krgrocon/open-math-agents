"""Generate and verify exact edge sets for the small point counts."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json
from random import Random


def nodes(b):
    return list(combinations(range(b),2))


def neighbors(vertices):
    return [{j for j,f in enumerate(vertices) if not (set(e)&set(f))} for e in vertices]


def link(i,j):
    return tuple(sorted((i,j)))


def check(b,links):
    v=nodes(b)
    assert len(set(links))==len(links)
    degree=Counter(k for e in links for k in e)
    assert all(0<=i<j<len(v) and set(v[i]).isdisjoint(v[j]) for i,j in links)
    assert max(degree.values(),default=0)<=2
    return sum(x==2 for x in degree.values())


def small():
    best={}
    for b in range(1,6):
        v=nodes(b)
        potential=[(i,j) for i,j in combinations(range(len(v)),2) if set(v[i]).isdisjoint(v[j])]
        for mask in range(1<<len(potential)):
            chosen=[e for k,e in enumerate(potential) if mask>>k&1]
            n=b+len(chosen)
            if n>15:
                continue
            degree=Counter(i for e in chosen for i in e)
            if max(degree.values(),default=0)>2:
                continue
            score=sum(x==2 for x in degree.values())
            if n not in best or score>best[n][0]:
                best[n]=(score,b,chosen)
    return best


def cycle(b,t):
    v=nodes(b)
    adj=neighbors(v)
    rng=Random(b*777+t)
    for trial in range(150):
        pool=set(rng.sample(range(len(v)),t))
        a=min(pool)
        visits=0
        def extend(path,left):
            nonlocal visits
            visits+=1
            if visits>10000:
                return
            if not left:
                if path[-1] in adj[a]:
                    return path
                return
            candidates=list(adj[path[-1]]&left)
            rng.shuffle(candidates)
            candidates.sort(key=lambda c:len(adj[c]&left))
            for c in candidates:
                found=extend(path+[c],left-{c})
                if found:return found
        found=extend([a],pool-{a})
        if found:
            return [link(i,j) for i,j in zip(found,found[1:]+found[:1])]
    raise RuntimeError((b,t))


def first_base(n):
    b=1
    while b*(b+1)//2<n:b+=1
    return b


if __name__=='__main__':
    best=small()
    records=[]
    for n in range(1,46):
        b=first_base(n)
        if n<=15:
            score,b,edges=best[n]
        else:
            score=n-b
            edges=cycle(b,score)
        target=[0,0,0,0,0,0,1,2,3,5,6,6][n-1] if n<=12 else n-first_base(n)
        assert b+len(edges)==n and check(b,edges)==target==score
        if n<=12:
            assert max(best[n][0],n-6)==target
        records.append(dict(N=n,anchors=b,four=score,links=edges))
    out=Path(__file__).resolve().with_name('every-size.json')
    out.write_text(json.dumps(records,indent=2)+'\n')
    print('Verified every small extremum:',[r['four'] for r in records[:15]])
    print('Constructed every remaining cycle through N=45.')
