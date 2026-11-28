import RowWitness
import ScaleCover
import FiniteCertified

/-! # Somu and Tran's two-pentagonal conjecture (OEIS A373687)

Each positive integer is the sum of a positive practical number and two
ordinary pentagonal numbers, both indexed by nonnegative integers.
-/

namespace PracticalPentagonal

theorem all_positive (n : ℕ) (hn : 0<n) :
    ∃ m k j : ℕ, 0 < m ∧ PracticalComplements.practical m ∧
      n = m + k*(3*k-1)/2 + j*(3*j-1)/2 := by
  change representations n
  by_cases hu : n≤3500000
  · exact all_to_3500000 hn hu
  have hz : signature n=1 ∨ signature n=4 := by unfold signature; split <;> simp
  obtain ⟨a,b,c,_,hb,hc,_,_,hs,hl,hh,hp⟩ := scale_cover (by omega : 3500000≤n) hz
  exact row_witness n a b c hb hc _ rfl hs hl hh hp

#print axioms all_positive

end PracticalPentagonal
