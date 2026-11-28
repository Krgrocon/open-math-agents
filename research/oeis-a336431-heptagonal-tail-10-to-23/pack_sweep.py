"""Write one byte per local interval decision and check it with a separate decoder."""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from verify import intervals


@lru_cache(maxsize=1000)
def arcs(lo,hi,a,f):
    result=[]
    for d,l,r in intervals(lo,hi,a,f):
        e=(d//(2*5**f)).bit_length()-1
        result.append((e,int(l<0 and r<=0),d,l,r))
    return result


def encode(lo,hi,a,b):
    output=bytearray()
    def visit(x,y,f):
        period=(2**(a+1))*5**f
        local=arcs(lo,hi,a,f)
        holes=[]
        while x<y:
            far,near,chosen,skip=x,y,None,255
            for e,side,d,left,right in local:
                j=(x-left)//d
                if j*d+right>far:
                    far=j*d+right
                    chosen=2*e+side
                if (j+1)*d+left<near:
                    near=(j+1)*d+left
                    skip=128+2*e+side
            if chosen is not None:
                output.append(chosen)
                x=min(y,far)
            else:
                output.append(skip)
                assert x<near and f<b
                holes.append((x,near))
                x=near
        for l,r in holes:
            for i in range(5):
                visit(l+i*period,r+i*period,f+1)
    visit(0,2**(a+1),0)
    return bytes(output)


def decode(data,lo,hi,a,b):
    pos=0
    def visit(x,y,f):
        nonlocal pos
        period=(2**(a+1))*5**f
        holes=[]
        while x<y:
            raw=data[pos]
            pos+=1
            gap=raw>=128
            if raw!=255:
                e=(raw%128)//2
                side=raw%2
                (d,l,r),=[(d,l,r) for ee,s,d,l,r in arcs(lo,hi,a,f) if ee==e and s==side]
                j=(x-l)//d
                edge=(j+1)*d+l if gap else j*d+r
                end=min(y,edge)
                if not gap:
                    assert j*d+l<=x<end<=j*d+r
            else:
                end=y
            assert x<end<=y
            if gap:
                assert f<b
                holes.append((x,end))
            x=end
        for l,r in holes:
            for k in range(5):
                visit(l+k*period,r+k*period,f+1)
    visit(0,2**(a+1),0)
    assert pos==len(data)


if __name__=='__main__':
    root=Path(__file__).resolve().parent
    obj=json.loads((root/'upper200.json').read_bytes())
    assert not obj['missing']
    packed=bytearray()
    offsets=[0]
    for band in obj['leaves']:
        stream=encode(*band)
        decode(stream,*band)
        packed.extend(stream)
        offsets.append(len(packed))
    (root/'upper200.bin').write_bytes(packed)
    (root/'upper200-offsets.json').write_text(json.dumps(offsets),encoding='ascii')
    print(len(packed),sha256(packed).hexdigest())
