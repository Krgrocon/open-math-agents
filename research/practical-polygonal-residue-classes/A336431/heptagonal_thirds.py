"""Replay the exact one-third and one-ninth class results for Sun, Conjecture 1."""
from hashlib import sha256
import json
from pathlib import Path
from heptagonal_intervals import intervals


ROOT=Path(__file__).resolve().parent
START=100_000
A=6


def finite():
    # For each n, recursively strip its largest prime power; test the
    # Stewart-Sierpinski criterion and compute the divisor sum.
    largest=[0]*(START+1)
    for p in range(2,START+1):
        if not largest[p]:
            for m in range(p,START+1,p):
                largest[m]=p
    practical=bytearray(START+1)
    sig=[0]*(START+1)
    practical[1]=sig[1]=1
    for i in range(2,START+1):
        p=largest[i]
        rest,power=i,1
        while rest%p==0:
            rest//=p
            power*=p
        sig[i]=sig[rest]*((p*power-1)//(p-1))
        practical[i]=practical[rest] and p<=sig[rest]+1
    bits=int.from_bytes(bytes(practical),'little')
    once=twice=0
    mask=(1<<(8*(START+1)))-1
    for k in range(-201,202):
        g=k*(5*k-3)//2
        if g>START: continue
        row=(bits<<(8*g)) & mask
        twice |= once & row
        once |= row
    assert 201*(5*201-3)//2>START
    once=once.to_bytes(START+1,'little')
    twice=twice.to_bytes(START+1,'little')
    assert all(once[1:])
    return [i for i in range(1, START+1) if not twice[i] and (i%3==1 or i%9==0)]


def cover(v,q,r):
    rows=intervals(START,A,v,q,r,2)
    cursor=START
    proof=[]
    while cursor<=25*START:
        row=max((row for row in rows if row[0]<=cursor),key=lambda row:row[1])
        low,high,a,b,_=row
        assert low<=cursor<=high
        proof.append(dict(a=a,b=b,low=low,high=high))
        cursor=high+1
    return proof


def direct_gap_audit():
    # The common root modulo 5^b can translate all classes, leaving their gaps fixed.
    # Compare actual finite-field roots with the offset formulas by evaluating F.
    cases=0
    for q,r in [(3,1),(9,0)]:
        for n in range(64*q):
            if (40*n+9-r*r)%q: continue
            v=next(10*k-3 for k in range(128) if (5*k*k-3*k-2*n)%128==0)%128
            v=min(v,128-v)
            for row in cover(v,q,r):
                a,b=row['a'],row['b']
                power=5**b
                period=(2**(a+1))*q
                roots=[j for j in range(period) if (5*(power*j)**2-3*power*j-2*n)%period==0]
                assert len(roots)==(4 if q==3 else 6)
                doubled=roots+[i+period for i in roots]
                gap=max(doubled[i+2]-x for i,x in enumerate(roots))*power
                radius=(gap+1)//2
                assert (5*radius**2+3*radius)//2+1==row['low']
                cases+=1
    return cases


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Checks require standard Python without -O.')
    cert={'start':START,'max_exponent':A,'classes':{},'finite_singletons':finite()}
    for q,r in [(3,1),(9,0)]:
        cert['classes'][str(q)]={str(v):cover(v,q,r) for v in range(1,64,2)}
    cert['direct_modular_checks']=direct_gap_audit()
    content=(json.dumps(cert,indent=2)+'\n').encode()
    dest=ROOT/'heptagonal-thirds.json'
    import sys
    if sys.argv[1:]==['--write']:
        dest.write_bytes(content)
    else:
        assert dest.read_bytes()==content
    print('singletons',cert['finite_singletons'],'checks',cert['direct_modular_checks'],'sha256',sha256(content).hexdigest())
