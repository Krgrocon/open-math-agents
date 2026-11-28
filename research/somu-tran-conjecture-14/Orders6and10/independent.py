"""Check every concrete gap and independently find and check finite witnesses."""
import json
from pathlib import Path


def polygon(a,k):
    return k*(1+a*(k-1))


def practical_table(limit):
    largest=[0]*(limit+1)
    for p in range(2,limit+1):
        if largest[p]==0:
            for k in range(p,limit+1,p):largest[k]=p
    sig=[0]*(limit+1)
    ok=bytearray(limit+1)
    sig[1]=ok[1]=1
    for k in range(2,limit+1):
        p=largest[k]
        m=k
        while m%p==0: m//=p
        sig[k]=sig[m]*((p*(k//m)-1)//(p-1))
        ok[k]=ok[m] and p<=sig[m]+1
    return ok,sig


def check_residues(a,c,g):
    unit=1%c
    checked=0
    while True:
        for n in range(c):
            # k0 may depend on j. The same j must work for every k0.
            for j in range(c):
                need=(n-polygon(a,j))%c
                good={k for k in range(c) if polygon(a,k)%c==need}
                possible_starts={(k-unit*i)%c for k in good for i in range(g)}
                if len(possible_starts)==c:break
            else:raise ValueError(('Bad gap',a,c,g,unit,n))
            checked+=1
        unit=2*unit%c
        if unit==1%c:return checked


def check_start(a,start,ok):
    values=[]
    k=0
    while polygon(a,k)<start:
        values.append(polygon(a,k))
        k+=1
    for n in range(1,start+1):
        for y in values:
            if y>=n:break
            found=False
            for x in values:
                if x+y>=n:break
                if ok[n-x-y]:
                    found=True
                    break
            if found:break
        else:raise ValueError(('Missing case',a,n))
        if not found:raise ValueError(('Missing case',a,n))


if __name__=='__main__':
    if not __debug__: raise SystemExit('Use Python without -O.')
    records=json.loads(Path(__file__).with_name('certificate.json').read_bytes())
    for s,auth in records.items():
        a=(int(s)-2)//2
        t=auth['seed']
        ok,sig=practical_table(t)
        check_start(a,t,ok)
        point=t
        checks=0
        for row in auth['rows']:
            v=1<<row['a']
            c,g=row['c'],row['g']
            m=v*c
            checks+=check_residues(a,c,g)
            assert ok[m]
            assert row['low']==a*(v*g)**2+polygon(a,c-1)+1
            assert row['high']==m*(sig[m]+1)
            assert row['low']<=point<=row['high']
            point=row['high']+1
        assert point>4*t
        print('Order',s,':',t,'direct finite witnesses;',checks,'translation-independent local checks')
