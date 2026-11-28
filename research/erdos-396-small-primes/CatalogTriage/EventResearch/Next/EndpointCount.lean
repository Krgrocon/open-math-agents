import CatalogTriage.EventResearch.Next.KummerDigits
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Associated

namespace Erdos396SmallPrimes

/-- An explicit count for a fixed prime in any initial interval of endpoints. -/
theorem centralBinom_endpoint_bound {p L : ℕ} (hp : p.Prime) (hL : L ≤ p) (X j : ℕ) :
    ((Finset.range X).filter (fun n => n % p < L ∧ (Nat.centralBinom n).factorization p = 0)).card ≤
      (X / p^(j+1) + 1) * (L * ((p+1)/2)^j) := by
  let b := p^(j+1)
  let targets := appendDigits p (words p ((p+1)/2) j) L
  let blocks := (Finset.range (X/b+1)).product targets
  let endpoints := (Finset.range X).filter (fun n => n % p < L ∧ (Nat.centralBinom n).factorization p = 0)
  have hmaps : Set.MapsTo (fun n : ℕ => (n/b, n%b)) endpoints blocks := by
    intro n hn
    obtain ⟨hnX, hr, hz⟩ := Finset.mem_filter.mp hn
    have hnle := Nat.le_of_lt (Finset.mem_range.mp hnX)
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnle)), ?_⟩
    apply kummer_residue_mem hp hL hr _ j
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using hz
  have inj : Set.InjOn (fun n : ℕ => (n/b, n%b)) (endpoints : Set ℕ) := by
    intro x _ y _ eq
    have q := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    change x / b = y / b at q
    change x % b = y % b at r
    calc
      x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
      _ = y % b + b * (y / b) := by rw [q,r]
      _ = y := Nat.mod_add_div y b
  calc
    _ ≤ blocks.card := Finset.card_le_card_of_injOn _ hmaps inj
    _ = _ := (Finset.card_product _ _).trans (by rw [Finset.card_range, count_shifted_no_carry_words hp.pos hL])

#print axioms centralBinom_endpoint_bound

theorem product_residue {p L n : ℕ} (hp : p.Prime) (hL : L ≤ p) (hn : L ≤ n)
    (hdiv : p ∣ n.descFactorial L) : n % p < L := by
  rw [Nat.descFactorial_eq_prod_range] at hdiv
  obtain ⟨i, hi, hiDiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
  have hiL := Finset.mem_range.mp hi
  have hip : i < p := lt_of_lt_of_le hiL hL
  have hin : i ≤ n := by omega
  obtain ⟨t, ht⟩ := hiDiv
  have decomp : n = i + p*t := by omega
  rw [decomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  exact hiL

theorem shifted_simple_obstruction_bound {p L : ℕ} (hp : p.Prime) (hL : L ≤ p) (X j : ℕ) :
    ((Finset.range X).filter (fun n => L ≤ n ∧ p ∣ n.descFactorial L ∧
      (Nat.centralBinom n).factorization p = 0)).card ≤
      (X / p^(j+1) + 1) * (L * ((p+1)/2)^j) := by
  apply le_trans _ (centralBinom_endpoint_bound hp hL X j)
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnX, hnL, hd, hz⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hnX, product_residue hp hL hnL hd, hz⟩

#print axioms shifted_simple_obstruction_bound

end Erdos396SmallPrimes
