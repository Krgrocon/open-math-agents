import CatalogTriage.A336431.Closure.Singletons.Listed
import CatalogTriage.A336431.Closure.Singletons.Positive

namespace HeptagonalSingletons

open OMA.S_oeis_a336431 HeptagonalAnnulus

theorem all_small (n : ℕ) (hn : 0 < n) (hu : n ≤ 5591) :
    0 < (heptagonalIndices n).ncard ∧ ((heptagonalIndices n).ncard = 1 ↔ n ∈ singletons) := by
  by_cases hm : n ∈ singletons
  · have hc := all_listed hm
    rw [hc]
    exact ⟨by decide,iff_of_true rfl hm⟩
  · have hc := two_le_ncard (two_unlisted hn hu hm)
    exact ⟨by omega,⟨by omega,fun h => (hm h).elim⟩⟩

end HeptagonalSingletons

#print axioms HeptagonalSingletons.all_small
