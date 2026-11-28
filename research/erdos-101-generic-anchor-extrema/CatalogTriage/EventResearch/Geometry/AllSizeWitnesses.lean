import CatalogTriage.EventResearch.Geometry.AllSizesKernel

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

def row1 : Example := ⟨1,1,0,[]⟩
private theorem checked1 : check row1 = true := by decide +kernel
def row2 : Example := ⟨2,2,0,[]⟩
private theorem checked2 : check row2 = true := by decide +kernel
def row3 : Example := ⟨3,3,0,[]⟩
private theorem checked3 : check row3 = true := by decide +kernel
def row4 : Example := ⟨4,4,0,[]⟩
private theorem checked4 : check row4 = true := by decide +kernel
def row5 : Example := ⟨5,4,0,[(1,11)]⟩
private theorem checked5 : check row5 = true := by decide +kernel
def row6 : Example := ⟨6,4,0,[(1,11),(2,7)]⟩
private theorem checked6 : check row6 = true := by decide +kernel
def row7 : Example := ⟨7,5,1,[(1,13),(1,14)]⟩
private theorem checked7 : check row7 = true := by decide +kernel
def row8 : Example := ⟨8,5,2,[(1,13),(1,19),(2,19)]⟩
private theorem checked8 : check row8 = true := by decide +kernel
def row9 : Example := ⟨9,5,3,[(1,13),(1,19),(2,8),(2,19)]⟩
private theorem checked9 : check row9 = true := by decide +kernel
def row10 : Example := ⟨10,5,5,[(2,9),(2,19),(3,7),(3,9),(7,19)]⟩
private theorem checked10 : check row10 = true := by decide +kernel
def row11 : Example := ⟨11,5,6,[(1,14),(1,19),(2,9),(2,19),(3,9),(3,14)]⟩
private theorem checked11 : check row11 = true := by decide +kernel
def row12 : Example := ⟨12,5,6,[(1,13),(1,19),(2,9),(2,19),(3,7),(3,9),(4,7)]⟩
private theorem checked12 : check row12 = true := by decide +kernel
def row13 : Example := ⟨13,5,8,[(1,14),(1,19),(2,8),(2,19),(3,7),(3,14),(4,7),(4,8)]⟩
private theorem checked13 : check row13 = true := by decide +kernel
def row14 : Example := ⟨14,5,9,[(1,14),(1,19),(2,8),(2,9),(3,9),(3,14),(4,7),(4,8),(7,19)]⟩
private theorem checked14 : check row14 = true := by decide +kernel
def row15 : Example := ⟨15,5,10,[(1,13),(1,19),(2,8),(2,9),(3,9),(3,14),(4,7),(4,13),(7,19),(8,14)]⟩
private theorem checked15 : check row15 = true := by decide +kernel
def row16 : Example := ⟨16,6,10,[(1,23),(16,23),(5,16),(5,15),(11,15),(11,22),(2,22),(2,9),(9,29),(1,29)]⟩
private theorem checked16 : check row16 = true := by decide +kernel
def row17 : Example := ⟨17,6,11,[(1,29),(9,29),(4,9),(4,11),(11,16),(3,16),(3,10),(5,10),(5,8),(8,22),(1,22)]⟩
private theorem checked17 : check row17 = true := by decide +kernel
def row18 : Example := ⟨18,6,12,[(2,23),(10,23),(3,10),(3,8),(8,29),(9,29),(4,9),(4,15),(5,15),(5,16),(11,16),(2,11)]⟩
private theorem checked18 : check row18 = true := by decide +kernel
def row19 : Example := ⟨19,6,13,[(1,22),(8,22),(8,23),(2,23),(2,10),(10,15),(11,15),(3,11),(3,29),(9,29),(5,9),(5,16),(1,16)]⟩
private theorem checked19 : check row19 = true := by decide +kernel
def row20 : Example := ⟨20,6,14,[(1,23),(10,23),(10,17),(3,17),(3,29),(15,29),(4,15),(4,11),(2,11),(2,9),(5,9),(5,8),(8,22),(1,22)]⟩
private theorem checked20 : check row20 = true := by decide +kernel
def row21 : Example := ⟨21,6,15,[(1,29),(15,29),(10,15),(10,17),(3,17),(3,11),(11,16),(16,23),(2,23),(2,9),(4,9),(4,8),(5,8),(5,22),(1,22)]⟩
private theorem checked21 : check row21 = true := by decide +kernel
def row22 : Example := ⟨22,7,15,[(1,34),(17,34),(17,33),(20,33),(4,20),(4,41),(25,41),(12,25),(12,27),(2,27),(2,11),(6,11),(6,26),(18,26),(1,18)]⟩
private theorem checked22 : check row22 = true := by decide +kernel
def row23 : Example := ⟨23,7,16,[(1,19),(19,25),(20,25),(20,26),(9,26),(9,34),(10,34),(10,33),(2,33),(2,27),(12,27),(12,17),(5,17),(5,13),(13,18),(1,18)]⟩
private theorem checked23 : check row23 = true := by decide +kernel
def row24 : Example := ⟨24,7,17,[(1,26),(2,26),(2,12),(12,17),(5,17),(5,13),(3,13),(3,20),(20,33),(10,33),(6,10),(6,19),(19,25),(9,25),(4,9),(4,41),(1,41)]⟩
private theorem checked24 : check row24 = true := by decide +kernel
def row25 : Example := ⟨25,7,18,[(1,20),(20,25),(25,41),(18,41),(18,27),(9,27),(5,9),(5,10),(10,33),(13,33),(2,13),(2,26),(26,34),(17,34),(6,17),(6,11),(11,19),(1,19)]⟩
private theorem checked25 : check row25 = true := by decide +kernel
def row26 : Example := ⟨26,7,19,[(1,20),(12,20),(12,27),(2,27),(2,34),(5,34),(5,17),(11,17),(11,41),(3,41),(3,9),(9,26),(4,26),(4,13),(13,18),(6,18),(6,10),(10,19),(1,19)]⟩
private theorem checked26 : check row26 = true := by decide +kernel
def row27 : Example := ⟨27,7,20,[(1,25),(2,25),(2,12),(12,27),(18,27),(10,18),(10,33),(20,33),(3,20),(3,9),(5,9),(5,34),(19,34),(11,19),(6,11),(6,17),(4,17),(4,13),(13,26),(1,26)]⟩
private theorem checked27 : check row27 = true := by decide +kernel
def row28 : Example := ⟨28,7,21,[(1,34),(19,34),(10,19),(10,20),(20,26),(4,26),(4,13),(13,25),(2,25),(2,41),(9,41),(3,9),(3,33),(6,33),(6,17),(12,17),(12,18),(5,18),(5,11),(11,27),(1,27)]⟩
private theorem checked28 : check row28 = true := by decide +kernel
def row29 : Example := ⟨29,8,21,[(2,38),(31,38),(12,31),(12,55),(29,55),(29,39),(19,39),(14,19),(14,23),(11,23),(4,11),(4,46),(10,46),(10,28),(6,28),(6,47),(20,47),(20,30),(7,30),(7,13),(2,13)]⟩
private theorem checked29 : check row29 = true := by decide +kernel
def row30 : Example := ⟨30,8,22,[(1,47),(20,47),(20,31),(31,46),(23,46),(23,30),(5,30),(5,39),(2,39),(2,15),(15,19),(14,19),(14,37),(37,55),(12,55),(12,21),(11,21),(7,11),(7,29),(4,29),(4,22),(1,22)]⟩
private theorem checked30 : check row30 = true := by decide +kernel
def row31 : Example := ⟨31,8,23,[(1,38),(3,38),(3,14),(2,14),(2,28),(28,46),(7,46),(7,19),(12,19),(6,12),(6,13),(13,20),(20,29),(29,55),(5,55),(5,22),(11,22),(11,39),(10,39),(4,10),(4,47),(30,47),(1,30)]⟩
private theorem checked31 : check row31 = true := by decide +kernel
def row32 : Example := ⟨32,8,24,[(1,30),(23,30),(3,23),(3,55),(29,55),(14,29),(14,39),(10,39),(10,47),(28,47),(6,28),(6,19),(19,46),(7,46),(7,12),(5,12),(5,22),(22,31),(31,38),(11,38),(4,11),(4,15),(15,21),(1,21)]⟩
private theorem checked32 : check row32 = true := by decide +kernel
def row33 : Example := ⟨33,8,25,[(1,21),(21,39),(19,39),(19,46),(11,46),(11,55),(20,55),(5,20),(5,12),(2,12),(2,47),(6,47),(6,28),(23,28),(23,29),(14,29),(14,31),(31,37),(10,37),(10,38),(3,38),(3,13),(7,13),(7,22),(1,22)]⟩
private theorem checked33 : check row33 = true := by decide +kernel
def row34 : Example := ⟨34,8,26,[(1,20),(20,29),(22,29),(5,22),(5,31),(31,38),(19,38),(19,47),(4,47),(4,30),(12,30),(12,21),(7,21),(7,37),(6,37),(6,23),(11,23),(11,39),(3,39),(3,10),(10,46),(28,46),(13,28),(2,13),(2,55),(1,55)]⟩
private theorem checked34 : check row34 = true := by decide +kernel
def row35 : Example := ⟨35,8,27,[(1,46),(19,46),(7,19),(7,14),(14,29),(20,29),(11,20),(11,38),(2,38),(2,47),(22,47),(3,22),(3,13),(13,31),(12,31),(6,12),(6,23),(23,37),(15,37),(15,28),(21,28),(4,21),(4,55),(5,55),(5,10),(10,30),(1,30)]⟩
private theorem checked35 : check row35 = true := by decide +kernel
def row36 : Example := ⟨36,8,28,[(1,28),(23,28),(23,46),(12,46),(7,12),(7,19),(19,47),(38,47),(21,38),(14,21),(3,14),(3,15),(15,20),(20,29),(6,29),(6,11),(11,39),(2,39),(2,13),(13,55),(4,55),(4,30),(10,30),(5,10),(5,22),(22,31),(31,37),(1,37)]⟩
private theorem checked36 : check row36 = true := by decide +kernel
def row37 : Example := ⟨37,9,28,[(1,71),(31,71),(31,62),(7,62),(7,26),(26,51),(43,51),(17,43),(3,17),(3,16),(16,22),(22,35),(6,35),(6,14),(14,42),(25,42),(5,25),(5,34),(34,44),(32,44),(24,32),(8,24),(8,11),(11,53),(12,53),(4,12),(4,61),(1,61)]⟩
private theorem checked37 : check row37 = true := by decide +kernel
def row38 : Example := ⟨38,9,29,[(1,32),(32,44),(23,44),(23,33),(2,33),(2,41),(26,41),(26,43),(3,43),(3,51),(4,51),(4,62),(12,62),(12,52),(24,52),(24,35),(5,35),(5,13),(13,25),(14,25),(7,14),(7,42),(21,42),(21,53),(11,53),(11,71),(6,71),(6,31),(1,31)]⟩
private theorem checked38 : check row38 = true := by decide +kernel
def row39 : Example := ⟨39,9,30,[(1,61),(26,61),(26,43),(6,43),(6,71),(12,71),(12,22),(22,52),(24,52),(8,24),(8,34),(15,34),(3,15),(3,44),(11,44),(11,51),(25,51),(25,31),(5,31),(5,17),(17,21),(21,42),(42,53),(7,53),(7,13),(13,32),(16,32),(2,16),(2,62),(1,62)]⟩
private theorem checked39 : check row39 = true := by decide +kernel
def row40 : Example := ⟨40,9,31,[(1,35),(14,35),(14,62),(32,62),(17,32),(2,17),(2,34),(15,34),(15,44),(33,44),(7,33),(7,23),(4,23),(4,21),(21,51),(51,71),(13,71),(13,24),(24,52),(3,52),(3,53),(12,53),(12,26),(6,26),(6,16),(16,31),(11,31),(11,61),(8,61),(8,41),(1,41)]⟩
private theorem checked40 : check row40 = true := by decide +kernel
def row41 : Example := ⟨41,9,32,[(1,53),(25,53),(14,25),(14,21),(8,21),(8,52),(52,62),(12,62),(12,24),(24,32),(2,32),(2,16),(16,44),(34,44),(15,34),(5,15),(5,26),(26,41),(7,41),(7,22),(17,22),(3,17),(3,61),(11,61),(11,51),(31,51),(31,71),(23,71),(6,23),(6,13),(13,35),(1,35)]⟩
private theorem checked41 : check row41 = true := by decide +kernel
def row42 : Example := ⟨42,9,33,[(1,34),(2,34),(2,13),(13,26),(12,26),(12,71),(32,71),(25,32),(6,25),(6,31),(15,31),(15,44),(44,52),(4,52),(4,23),(23,61),(35,61),(11,35),(8,11),(8,24),(7,24),(7,41),(16,41),(3,16),(3,62),(14,62),(14,22),(22,33),(33,43),(5,43),(5,17),(17,21),(1,21)]⟩
private theorem checked42 : check row42 = true := by decide +kernel
def row43 : Example := ⟨43,9,34,[(1,62),(34,62),(17,34),(17,52),(33,52),(4,33),(4,21),(15,21),(15,41),(8,41),(8,16),(6,16),(6,71),(31,71),(2,31),(2,53),(13,53),(13,32),(24,32),(24,43),(14,43),(14,25),(25,35),(35,42),(7,42),(7,26),(12,26),(12,51),(3,51),(3,11),(11,61),(5,61),(5,44),(1,44)]⟩
private theorem checked43 : check row43 = true := by decide +kernel
def row44 : Example := ⟨44,9,35,[(1,51),(35,51),(35,43),(43,62),(21,62),(21,52),(4,52),(4,33),(7,33),(7,17),(17,41),(25,41),(15,25),(15,22),(22,32),(8,32),(8,12),(12,44),(6,44),(6,23),(23,71),(31,71),(14,31),(14,61),(2,61),(2,34),(24,34),(24,53),(13,53),(5,13),(5,26),(3,26),(3,16),(16,42),(1,42)]⟩
private theorem checked44 : check row44 = true := by decide +kernel
def row45 : Example := ⟨45,9,36,[(1,51),(34,51),(22,34),(17,22),(17,32),(24,32),(24,43),(8,43),(8,61),(5,61),(5,12),(12,26),(4,26),(4,16),(16,35),(35,42),(23,42),(15,23),(7,15),(7,41),(21,41),(21,62),(11,62),(3,11),(3,44),(44,52),(33,52),(33,71),(13,71),(2,13),(2,53),(6,53),(6,14),(14,25),(25,31),(1,31)]⟩
private theorem checked45 : check row45 = true := by decide +kernel
def examples : List Example := [row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45]
theorem all_small_witnesses :
    examples.map Example.n = List.range' 1 45 ∧ examples.all check = true := by
  constructor
  · decide +kernel
  · simp only [examples, List.all_cons, List.all_nil, Bool.true_and,
      checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40,checked41,checked42,checked43,checked44,checked45]

#print axioms all_small_witnesses
end Erdos101Secants.AllSizes
