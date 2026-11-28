import CatalogTriage.A336431.Closure.JoinedLean.OriginalIntervals.End2500000000000
import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.FirstGap

namespace HeptagonalAnnulus.Joined.OriginalIntervals

theorem extend_index_count {N M : ℕ} (allListed : 5591 ≤ N) (before : ExactThrough N)
    (later : ∀ {n : ℕ}, N < n → n ≤ M → 2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard) :
    ExactThrough M := by
  intro n positive upper
  by_cases initialRange : n ≤ N
  · exact before positive initialRange
  have multiple := later (by omega : N < n) upper
  have outside : n ∉ OMA.S_oeis_a336431.singletons := by
    intro member
    simp [OMA.S_oeis_a336431.singletons] at member
    omega
  exact ⟨by omega, ⟨by omega, fun member => (outside member).elim⟩⟩

theorem original_through_2537766564062 : ExactThrough 2537766564062 := by
  apply extend_index_count (N := 2500000000000) (M := 2537766564062) (by decide)
    original_through_2500000000000
  intro n lower upper
  exact FinitePartition.FirstGap.complete (by omega) upper

theorem singleton_count_2537766564062 :
    {n : ℕ | 0 < n ∧ n ≤ 2537766564062 ∧ (OMA.S_oeis_a336431.heptagonalIndices n).ncard = 1}.ncard = 39 :=
  singleton_count (M := 2537766564062) (by decide) original_through_2537766564062

end HeptagonalAnnulus.Joined.OriginalIntervals

#print axioms HeptagonalAnnulus.Joined.OriginalIntervals.extend_index_count
#print axioms HeptagonalAnnulus.Joined.OriginalIntervals.original_through_2537766564062
#print axioms HeptagonalAnnulus.Joined.OriginalIntervals.singleton_count_2537766564062
