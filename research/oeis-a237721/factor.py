"""Build complete p−1 factorizations only where the net lacks a large smooth factor."""
from pathlib import Path
import zlib

here=Path(__file__).resolve().parent
from flint import fmpz

used=set()
for line in zlib.decompress((here/'large-net.txt.zlib').read_bytes()).splitlines():
    p,f,q,g=map(int,line.split())
    if not f:used.add(p)
    if not g:used.add(q)

table={}
while used:
    p=used.pop()
    if p<65536 or p in table:continue
    fs=[(int(q),int(e)) for q,e in fmpz(p-1).factor()]
    table[p]=fs
    used.update(q for q,_ in fs if q>=65536 and q not in table)
raw=''.join(' '.join(map(str,[p,*[v for qe in table[p] for v in qe]]))+'\n' for p in sorted(table))
(here/'generic-factors.txt.zlib').write_bytes(zlib.compress(raw.encode(),9))
print(len(table),'distinct complete factorizations generated')
