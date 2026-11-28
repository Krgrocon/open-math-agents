"""Exact rational recheck for all disjoint-chord intersections of twelve anchors."""
from collections import Counter
from itertools import combinations
from math import comb,gcd
from pathlib import Path
import json
from anchors import cross

root=Path(__file__).resolve().parent
anchors=next(row['anchors'] for row in json.loads((root/'all-anchors.json').read_bytes()) if row['b']==12)
points=[tuple(p) for p in anchors]
chords={e:cross(points[e[0]],points[e[1]]) for e in combinations(range(12),2)}
expected={e:list(e) for e in chords}
for e,f in combinations(chords,2):
    if set(e).isdisjoint(f):
        point=cross(chords[e],chords[f])
        assert point[2]
        expected[e].append(len(points))
        expected[f].append(len(points))
        points.append(point)
assert len(points)==len(set(points))==1497
for e,l in chords.items():
    indices=[i for i,p in enumerate(points) if sum(x*y for x,y in zip(l,p))==0]
    assert indices==sorted(expected[e]) and len(indices)==47
incidences=Counter()
for i,(x,y,z) in enumerate(points):
    directions=Counter()
    for j,(u,v,w) in enumerate(points):
        if i==j: continue
        dx=u*z-x*w
        dy=v*z-y*w
        div=gcd(dx,dy)
        assert div
        if dx<0 or (not dx and dy<0):div=-div
        directions[dx//div,dy//div]+=1
    incidences.update(directions.values())
assert set(incidences)=={1,46} and incidences[46]==66*47
assert incidences[1]==2*(comb(1497,2)-66*comb(47,2))
print('1497 distinct rational points; 66 named 47-point lines;',incidences[1]//2,'ordinary lines; no other line with three points.')
