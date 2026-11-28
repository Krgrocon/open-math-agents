import CatalogTriage.SomuTran14.Unified.Five
import CatalogTriage.SomuTran14.Order7.Lean.Theorem

namespace SomuTran14

/-- Somu and Tran, Conjecture 14. Both polygonal indices may be zero. -/
theorem conjecture14 {s : ℕ} (hs : s ∈ ({4,5,6,7,8,10} : Finset ℕ)) (n : ℕ) (hn : 0 < n) :
    ∃ t i j : ℕ, 0 < t ∧ PracticalComplements.practical t ∧
      n = t + polygon s i + polygon s j := by
  by_cases h : s = 7
  · subst s
    simpa only [polygon_seven, SomuTranFinite.Rep, SomuTranFinite.hept] using
      SomuTranHept.heptagonal n hn
  · apply five_orders _ n hn
    simpa only [Finset.mem_insert, Finset.mem_singleton, h, false_or] using hs

#print axioms conjecture14

end SomuTran14
