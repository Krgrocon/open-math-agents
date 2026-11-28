import Init

namespace Erdos101Secants.AllSizes

def bound (n : Nat) := ([0,0,0,0,0,0,0,1,2,3,5,6,6] : List Nat)[n]?.getD 0
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (i,j)

def kneser (b : Nat) : List (Nat × Nat) :=
  let chords := pairs b
  (pairs chords.length).filter fun (i,j) =>
    let x := chords[i]!
    let y := chords[j]!
    x.1 != y.1 && x.1 != y.2 && x.2 != y.1 && x.2 != y.2

/-- For each possible link, either omit it, or include it if neither endpoint already has degree two. -/
def allPass (b : Nat) : List (Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], _, _, count, four => decide (12 < b+count ∨ four ≤ bound (b+count))
  | (i,j)::rest, used, saturated, count, four =>
    allPass b rest used saturated count four &&
      (saturated.testBit i || saturated.testBit j ||
       let mask := (1 <<< i) ||| (1 <<< j)
       allPass b rest (used ||| mask) (saturated ||| (used &&& mask)) (count+1)
         (four+(used.testBit i).toNat+(used.testBit j).toNat))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustive_small : ([1,2,3,4,5] : List Nat).all (fun b => allPass b (kneser b) 0 0 0 0) = true := by
  decide +kernel

#print axioms exhaustive_small
end Erdos101Secants.AllSizes
