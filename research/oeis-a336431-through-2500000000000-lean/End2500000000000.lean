import CatalogTriage.A336431.Closure.JoinedLean.OriginalIntervals.Core
import CatalogTriage.A336431.Closure.JoinedLean.LowRaw.Link21
import CatalogTriage.A336431.Closure.JoinedLean.HighBatch.All
import CatalogTriage.A336431.Closure.JoinedLean.HighBatch.H3.All

namespace HeptagonalAnnulus.Joined.OriginalIntervals
private theorem exact_156250000000 : ExactThrough 156250000000 := LowOctaves.Through28.exact_from_one
private theorem exact_625000000000 : ExactThrough 625000000000 := by
  apply extend (N:=156250000000) (M:=625000000000) (by decide) exact_156250000000
  intro n lower upper
  exact HighBatch.All.complete (by omega) upper
private theorem exact_2500000000000 : ExactThrough 2500000000000 := by
  apply extend (N:=625000000000) (M:=2500000000000) (by decide) exact_625000000000
  intro n lower upper
  exact HighBatch.H3.All.complete (by omega) upper
theorem original_through_2500000000000 {n : ℕ} (positive : 0<n) (upper : n≤2500000000000) :
    0<(OMA.S_oeis_a336431.heptagonalIndices n).ncard ∧
    ((OMA.S_oeis_a336431.heptagonalIndices n).ncard=1 ↔ n∈OMA.S_oeis_a336431.singletons) :=
  exact_2500000000000 positive upper
theorem singleton_count_2500000000000 :
    {n : ℕ | 0<n ∧ n≤2500000000000 ∧ (OMA.S_oeis_a336431.heptagonalIndices n).ncard=1}.ncard=39 :=
  singleton_count (M:=2500000000000) (by decide) exact_2500000000000
end HeptagonalAnnulus.Joined.OriginalIntervals
#print axioms HeptagonalAnnulus.Joined.OriginalIntervals.original_through_2500000000000
#print axioms HeptagonalAnnulus.Joined.OriginalIntervals.singleton_count_2500000000000
