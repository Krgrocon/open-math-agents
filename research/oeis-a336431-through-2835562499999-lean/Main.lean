import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.CombinedPrefix.Logic
import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.PrefixFive

namespace HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix

open OMA.S_oeis_a336431
open OriginalIntervals

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_through : ExactThrough 2835562499999 := by
  apply extend_index_count (N := 2537766564062) (M := 2835562499999) (by decide)
    original_through_2537766564062
  intro n lower upper
  exact PrefixFive.complete (by omega) upper

theorem singleton_set_exact :
    {n : ℕ | 0 < n ∧ n ≤ 2835562499999 ∧ (heptagonalIndices n).ncard = 1} =
      (singletons : Set ℕ) :=
  singleton_set (M := 2835562499999) (by decide) original_through

theorem singleton_count_exact :
    {n : ℕ | 0 < n ∧ n ≤ 2835562499999 ∧ (heptagonalIndices n).ncard = 1}.ncard = 39 :=
  singleton_count (M := 2835562499999) (by decide) original_through

theorem spans_sound {n : ℕ} {s : ℕ × ℕ} (hs : s ∈ PrefixFive.spans)
    (lo : s.1 ≤ n) (hi : n ≤ s.2) : 2 ≤ (heptagonalIndices n).ncard := by
  simp only [PrefixFive.spans,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_le_ncard (UpperCells.C0000Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0001Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0002Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0003Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0004Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0019Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0021Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0042Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0043Cached.complete lo hi)
  · exact two_le_ncard (UpperCells.C0256Cached.complete lo hi)

theorem registered_iff : (conjectureOne ∧ conjectureTwo) ↔ AllRemaining := by
  apply registered_iff_of_spans
  intro n s member hlow hhigh
  exact spans_sound (show s ∈ PrefixFive.spans from member) hlow hhigh

end HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix

#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.original_through
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.singleton_set_exact
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.singleton_count_exact
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.count
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.bounds
#print axioms HeptagonalAnnulus.Joined.FinitePartition.CombinedPrefix.registered_iff
