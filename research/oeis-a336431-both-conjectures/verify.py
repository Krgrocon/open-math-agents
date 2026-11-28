"""Check how the three independently replayable proof packages fit together."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parent
PARTS=['a336431-finite-joined-bridge.zip','heptagonal-tail-1e23.zip','a336431-generalized-pentagonal.zip']


def practical(n):
    if n<1:
        return False
    total=1
    q=2
    left=n
    while q*q<=left:
        if left%q==0:
            if q>total+1:
                return False
            power=1
            while left%q==0:
                left//=q
                power*=q
            total*=(q*power-1)//(q-1)
        q=3 if q==2 else q+2
    return left==1 or left<=total+1


def main():
    with ZipFile(ROOT/PARTS[0]) as fin,ZipFile(ROOT/PARTS[1]) as tail,ZipFile(ROOT/PARTS[2]) as pen:
        assert all(z.testzip() is None for z in [fin,tail,pen])
        early=json.loads(fin.read('PrimeBridge10/finite/result-A336431.json'))
        middle=json.loads(fin.read('joined-result.json'))
        late=json.loads(tail.read('upper200.json'))
        source=pen.read('statements/oeis-a336431.lean')
        assert sha256(source).hexdigest()=='14819a18501e841a8612f64473ed6876f8321177a132894aee518a2a3c9f56b3'
        declaration=source.decode().split('def singletons : Finset ℕ :=')[1].split('def conjectureOne')[0]
        unique=list(map(int,re.findall(r'\d+',declaration)))
        assert len(unique)==len(set(unique))==39 and max(unique)==5591
        assert early['fewer_than_two']==[[v,1] for v in unique] and early['deviations']==[]
        for n in unique:
            bound=isqrt(n)
            witnesses=[k for k in range(-bound,bound+1) if practical(n-k*(5*k-3)//2)]
            assert len(witnesses)==1
        assert early['limit']+1==middle['first']==10**10+1
        assert middle['nominal_bands']==middle['checked_bands']==5500
        assert middle['depth_trace_sha256']=='33fb7acad685996c069fda0e9967983071a8d0b5a8b47db4ef672479cd186c3a'
        assert middle['last']==5*(125000*2**21)**2//2
        assert sum(o['progression_integers'] for o in middle['octaves'])==5654695
        assert len(middle['residual_witnesses'])==39 and not set(unique).intersection(map(int,middle['residual_witnesses']))
        for key,(x,y) in middle['residual_witnesses'].items():
            n=int(key)
            assert x!=y and middle['first']<=n<=middle['last']
            for k in (x,y):
                v=n-k*(5*k-3)//2
                assert v>0
                left=v
                sigma=1
                for p in (2,5):
                    power=1
                    while left%p==0:
                        left//=p
                        power*=p
                    sigma*=(p*power-1)//(p-1)
                assert (v//left)%4==0 and left<=sigma+1
        n0=5*late['start']**2//2
        assert n0==10**23<=middle['last'] and late['stop']==2*late['start']
        assert len(late['leaves'])==193 and not late['missing']
        assert late['leaves'][0][0]==late['start'] and late['leaves'][-1][1]==late['stop']
        assert all(a[1]==b[0] for a,b in zip(late['leaves'],late['leaves'][1:]))
        verdict=json.loads(pen.read('staged-step-verdict.json'))
        assert verdict['ok'] and verdict['verdict']=='accepted' and verdict['target']=='OMA.R_oeis_a336431_R1.H2'
        print('39 original singleton values, 78 middle-range witnesses, 5500 finite bands, 193 tail bands; endpoints overlap.')
        print('Pentagonal target:',verdict['target'],verdict['reason'])


if __name__=='__main__':
    main()
