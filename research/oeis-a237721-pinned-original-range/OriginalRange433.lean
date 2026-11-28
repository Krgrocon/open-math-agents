import OMAReductions.R_oeis_a237721_R1
import QuarticPrimeCounts.RangeGeometry
import QuarticPrimeCounts.Compact.PackedComplete

namespace QuarticPrimeCounts.PinnedOriginalRange

open OMA.S_oeis_a237721 OMA.R_oeis_a237721_R1

theorem finite_supply : H2 := by
  intro R lo hi
  exact A237721Lite.complete lo hi

private theorem certified_count : QuarticPrimeCounts.RangeGeometry.Counting a where
  windows := two_of_windows
  small := two_small
  tiny := small_exact

theorem original_through {n : ℕ} (hi : n ≤ 2905435453380973424) :
    (1<n → 0<a n) ∧ (a n=1 ↔ n ∈ ({2,9,10,11,12,15,16,17} : Finset ℕ)) :=
  QuarticPrimeCounts.RangeGeometry.original_through_of_net certified_count finite_supply hi

end QuarticPrimeCounts.PinnedOriginalRange

#print axioms QuarticPrimeCounts.PinnedOriginalRange.finite_supply
#print axioms QuarticPrimeCounts.PinnedOriginalRange.original_through
