import CatalogTriage.A336431.Conjecture2
import CatalogTriage.A336431.Closure.JoinedLean.OriginalIntervals.End2500000000000
import CatalogTriage.A336431.Closure.JoinedLean.ChordUnion.Tail
import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Survey33.ProofVacant
import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.Cells.Physical.C0019

namespace HeptagonalAnnulus.Joined.FinitePartition.RegisteredRemainder

open OMA.S_oeis_a336431

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inCell19 (t : Tile) : Bool :=
  decide (4061818809761 ≤ t.lo ∧ t.hi ≤ 4103786096639)

def remaining : List Tile :=
  (residual Survey33.FirstSix.six).filter (fun t => !inCell19 t)

theorem remaining_count : remaining.length = 1240 := by decide +kernel

theorem remaining_bounds :
    remaining.all (fun t => decide
      (2537766564063 ≤ t.lo ∧ t.lo ≤ t.hi ∧ t.hi < 77519308295025000000000)) = true := by
  decide +kernel

/-- The only judgments still needed from the finite arithmetic certificates. -/
def AllRemaining : Prop :=
  ∀ t ∈ remaining, ∀ n : ℕ, t.lo ≤ n → n ≤ t.hi → 2 ≤ (heptagonalIndices n).ncard

private theorem unlisted {n : ℕ} (past : 5591 < n) : n ∉ singletons := by
  intro member
  simp [singletons] at member
  omega

theorem registered_iff :
    (conjectureOne ∧ conjectureTwo) ↔ AllRemaining := by
  constructor
  · rintro ⟨one, _⟩ t member n lower upper
    have bounds := of_decide_eq_true (List.all_eq_true.mp remaining_bounds t member)
    obtain ⟨pos,unique⟩ := one n (by omega)
    have outside := unlisted (n:=n) (by omega)
    have neq : (heptagonalIndices n).ncard ≠ 1 := fun e => outside (unique.mp e)
    omega
  · intro cells
    constructor
    · intro n positive
      by_cases initial : n ≤ 2500000000000
      · exact OriginalIntervals.original_through_2500000000000 positive initial
      have two : 2 ≤ (heptagonalIndices n).ncard := by
        by_cases tail : 77519308295025000000000 ≤ n
        · exact ChordUnion.count_at_least_two tail
        rcases Survey33.FirstSix.reduced (n:=n) (by omega) (by omega) with ⟨t,member,lo,hi⟩ | yes
        · by_cases inside : inCell19 t = true
          · obtain ⟨low19,high19⟩ := of_decide_eq_true inside
            exact two_le_ncard (UpperCells.C0019.complete (low19.trans lo) (hi.trans high19))
          · have mem : t ∈ remaining := List.mem_filter.mpr ⟨member,by simpa using inside⟩
            exact cells t mem n lo hi
        · exact yes
      exact ⟨by omega, ⟨by omega, fun member => (unlisted (by omega) member).elim⟩⟩
    · intro n positive
      obtain ⟨t,ht,practical,k,eqn⟩ := SunPentagonal.conjecture_two n positive
      exact ⟨t,⟨ht,practical⟩,k,eqn⟩

end HeptagonalAnnulus.Joined.FinitePartition.RegisteredRemainder

#print axioms HeptagonalAnnulus.Joined.FinitePartition.RegisteredRemainder.remaining_count
#print axioms HeptagonalAnnulus.Joined.FinitePartition.RegisteredRemainder.remaining_bounds
#print axioms HeptagonalAnnulus.Joined.FinitePartition.RegisteredRemainder.registered_iff
