import CatalogTriage.EventResearch.Next.NoCarryWords
import Mathlib.Data.Nat.Choose.Factorization

namespace Erdos396SmallPrimes

theorem no_carry_mod {p n : ℕ} (hp : p.Prime)
    (hzero : (Nat.choose (n+n) n).factorization p = 0) (i : ℕ) :
    n % p^(i+1) + n % p^(i+1) < p^(i+1) := by
  let b := max (Nat.log p (n+n)) (i+1) + 1
  have hb : Nat.log p (n+n) < b := Nat.lt_succ_of_le (le_max_left _ _)
  have hi : i+1 < b := Nat.lt_succ_of_le (le_max_right _ _)
  simp only [Nat.factorization_choose' hp hb, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_Ico, not_le, and_imp] at hzero
  exact hzero (by omega) hi

theorem digit_lt_half {p n : ℕ} (hp : p.Prime)
    (hz : (Nat.choose (n+n) n).factorization p = 0) (i : ℕ) :
    n / p^i % p < (p+1)/2 := by
  have hn := no_carry_mod hp hz i
  rw [pow_succ, Nat.mod_mul] at hn
  by_contra! h
  have hdouble : p ≤ n / p^i % p + n / p^i % p := by omega
  have bound := Nat.mul_le_mul_left (p^i) hdouble
  rw [Nat.mul_add] at bound
  have low : p^i * (n / p^i % p) ≤ n % p^i + p^i * (n / p^i % p) := Nat.le_add_left _ _
  exact (Nat.not_lt_of_ge (bound.trans (Nat.add_le_add low low))) hn

theorem residue_mem_words {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (n j : ℕ)
    (h : ∀ i < j, n / p^i % p < m) : n % p^j ∈ words p m j := by
  induction j generalizing n with
  | zero => simp [words, Nat.mod_one]
  | succ j ih =>
    rw [words, mem_appendDigits hp hm, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p (p^j))]
    constructor
    · apply ih
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (i+1) (Nat.succ_lt_succ hi)
    · simpa using h 0 (Nat.zero_lt_succ j)

theorem kummer_residue_mem {p L n : ℕ} (hp : p.Prime) (hL : L ≤ p)
    (hres : n % p < L) (hz : (Nat.choose (n+n) n).factorization p = 0) (j : ℕ) :
    n % p^(j+1) ∈ appendDigits p (words p ((p+1)/2) j) L := by
  rw [mem_appendDigits hp.pos hL, pow_succ', Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p (p^j))]
  refine ⟨residue_mem_words hp.pos (by omega) _ _ ?_, hres⟩
  intro i _
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact digit_lt_half hp hz (i+1)

#print axioms kummer_residue_mem
#print axioms no_carry_mod
#print axioms digit_lt_half

end Erdos396SmallPrimes
