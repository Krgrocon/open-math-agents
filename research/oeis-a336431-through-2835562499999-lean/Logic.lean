import CatalogTriage.A336431.Closure.JoinedLean.OriginalIntervals.End2537766564062
import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.RegisteredRemainder

namespace HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix

open OMA.S_oeis_a336431

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def spans : List (ℕ × ℕ) :=
  [(2537766564063,2626460000999),(2684524793761,2730062500000),
   (2730062500000,2738742888999),(2750923825563,2830240000000),
   (2830240000000,2835562500000),(4061818809761,4103786096639),
   (4416413227211,4422250000000),(6909765625000,6941222595999),
   (6987823086241,6988960000000),(262144000000000,262642310184959)]

def remaining : List Tile :=
  RegisteredRemainder.remaining.filter (fun t => !(certified spans t))

def AllRemaining : Prop :=
  ∀ t ∈ remaining, ∀ n : ℕ, t.lo ≤ n → n ≤ t.hi → 2 ≤ (heptagonalIndices n).ncard

theorem count : remaining.length = 1232 := by decide +kernel

theorem bounds : remaining.all (fun t => decide
    (2835562500000 ≤ t.lo ∧ t.lo ≤ t.hi ∧ t.hi < 77519308295025000000000)) = true := by
  decide +kernel

theorem registered_iff_of_spans (proven : ∀ {n : ℕ} {s : ℕ × ℕ}, s ∈ spans →
    s.1 ≤ n → n ≤ s.2 → 2 ≤ (heptagonalIndices n).ncard) :
    (conjectureOne ∧ conjectureTwo) ↔ AllRemaining := by
  constructor
  · intro both t ht n hlow hhigh
    exact RegisteredRemainder.registered_iff.mp both t (List.mem_filter.mp ht).1 n hlow hhigh
  · intro rest
    apply RegisteredRemainder.registered_iff.mpr
    intro t ht n hlow hhigh
    cases hit : certified spans t with
    | false =>
      exact rest t (List.mem_filter.mpr ⟨ht, by simp [hit]⟩) n hlow hhigh
    | true =>
      obtain ⟨s,member,inside⟩ := List.any_eq_true.mp hit
      obtain ⟨left,right⟩ := of_decide_eq_true inside
      exact proven member (Nat.le_trans left hlow) (Nat.le_trans hhigh right)

end HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix

#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.count
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.bounds
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.registered_iff_of_spans
