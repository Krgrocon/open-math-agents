"""Encode the small extremizers labeling each anchor pair (x,y) by b*x+y."""
from itertools import combinations
import json
from pathlib import Path

root = Path(__file__).resolve().parent
rows = json.loads((root/'every-size.json').read_bytes())
lines = ['''import CatalogTriage.EventResearch.Geometry.AllSizesKernel

namespace Erdos101Secants.AllSizes
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Example where
  n : Nat
  b : Nat
  four : Nat
  links : List (Nat × Nat)

def validLink (b : Nat) (ij : Nat × Nat) : Bool :=
  let i := ij.1
  let j := ij.2
  let x := i / b
  let y := i % b
  let u := j / b
  let v := j % b
  decide (0 < b ∧ i < j ∧ x < y ∧ u < v ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v)

def check (w : Example) : Bool :=
  let ends := w.links.flatMap fun (i,j) => [i,j]
  let degrees := ends.eraseDups.map fun i => ends.count i
  w.n == w.b+w.links.length && decide w.links.Nodup && w.links.all (validLink w.b) &&
    degrees.all (· ≤ 2) && degrees.countP (· == 2) == w.four &&
    (if w.n ≤ 12 then w.four == bound w.n else
      decide ((w.b-1)*w.b < 2*w.n ∧ 2*w.n ≤ w.b*(w.b+1) ∧ w.four=w.n-w.b))
''']
for row in rows:
    n, b = row['N'], row['anchors']
    codes = [b*x+y for x,y in combinations(range(b),2)]
    links = ','.join(f'({codes[i]},{codes[j]})' for i,j in row['links'])
    lines.append(f"def row{n} : Example := ⟨{n},{b},{row['four']},[{links}]⟩")
    lines.append(f'private theorem checked{n} : check row{n} = true := by decide +kernel')
names = [str(row['N']) for row in rows]
lines.append('def examples : List Example := ['+','.join('row'+n for n in names)+']')
lines.append('''theorem all_small_witnesses :
    examples.map Example.n = List.range' 1 45 ∧ examples.all check = true := by
  constructor
  · decide +kernel
  · simp only [examples, List.all_cons, List.all_nil, Bool.true_and,''')
lines.append('      '+','.join('checked'+n for n in names)+']')
lines.append('\n#print axioms all_small_witnesses\nend Erdos101Secants.AllSizes\n')
(root/'AllSizeWitnesses.lean').write_text('\n'.join(lines),encoding='utf8')
