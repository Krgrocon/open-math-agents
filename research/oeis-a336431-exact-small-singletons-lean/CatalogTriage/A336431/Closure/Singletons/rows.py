"""Build complete positive witnesses and exclusion gaps for Sun's 39 inputs."""
from functools import lru_cache
from math import isqrt
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parent
STATEMENT=ROOT.parents[1]/'statements/oeis-a336431.lean'

@lru_cache(None)
def practical(t):
    if t<=0:
        return False,0
    tiny=[i for i in range(1,isqrt(t)+1) if t%i==0]
    ds=sorted(set(tiny+[t//i for i in tiny]))
    total=0
    for j,d in enumerate(ds):
        if d>total+1:
            return False,total+1
        total+=d
        if total>=t:
            return True,ds[:j+1]
    raise AssertionError(t)

def lista(nums):
    return '['+','.join(map(str,nums))+']'

def leanint(k):
    return str(k) if k>=0 else '('+str(k)+')'

def generate():
    section=STATEMENT.read_text(encoding='utf8').split('def singletons : Finset ℕ :=',1)[1].split('def conjectureOne',1)[0]
    targets=list(map(int,re.findall(r'\d+',section)))
    assert len(targets)==len(set(targets))==39 and max(targets)==5591
    out=['import CatalogTriage.A336431.Closure.Singletons.Core','',
        'namespace HeptagonalSingletons','open OMA.S_oeis_a336431','',
        'set_option maxRecDepth 16000','set_option maxHeartbeats 0','']
    for n in targets:
        gaps=[];matches=[]
        for k in range(-75,76):
            t=n-k*(5*k-3)//2
            good,proof=practical(t)
            if good:
                matches.append((k,t,proof))
                gaps.append(0)
            else:
                gaps.append(proof)
        (k,t,ds),=matches
        out+= [f'theorem at_{n} : heptagonalIndices {n} = {{({leanint(k)} : ℤ)}} := by',
              f'  apply singleton_cert (t:={t}) {lista(ds)} {lista(gaps)} <;> decide +kernel','']
    out+=['theorem all_listed {n : ℕ} (hn : n∈singletons) : (heptagonalIndices n).ncard=1 := by',
          '  simp only [singletons, Finset.mem_insert, Finset.mem_singleton] at hn',
          '  rcases hn with '+' | '.join('rfl' for _ in targets)]
    for n in targets:
        out+= [f'  · rw [at_{n}, Set.ncard_singleton]']
    out+=['','end HeptagonalSingletons','','#print axioms HeptagonalSingletons.all_listed']
    (ROOT/'Listed.lean').write_text('\n'.join(out)+'\n',encoding='utf8')
    print(len(targets),'listed inputs')


if __name__=='__main__':
    generate()
