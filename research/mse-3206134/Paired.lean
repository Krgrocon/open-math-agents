import Mathlib

namespace PalindromeProgressions

open Polynomial Finset

theorem middle_eq_sum_squares {F : Polynomial ℤ} {N : ℕ} (_hF : F.natDegree ≤ N) :
    (F * Polynomial.reflect N F).coeff N = ∑ i ∈ range (N + 1), (F.coeff i)^2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => F.coeff i * (Polynomial.reflect N F).coeff j) N]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ N := by simpa using hi
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N i),
    Nat.sub_sub_self hi', pow_two]

private theorem squared_gap {x y d : ℤ} (hd : d ≠ 0) (hgap : y - x = 9*d) :
    41 ≤ x^2 + y^2 := by
  have hpos := sq_pos_of_ne_zero hd
  have hbig : 1 ≤ d^2 := by omega
  have hdiff : (y-x)^2 = 81*d^2 := by rw [hgap]; ring
  have : 81 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  omega

theorem middle_ge_43 {F : Polynomial ℤ} {N j : ℕ} {d : ℤ} (hF : F.natDegree ≤ N)
    (h0 : F.coeff 0 = 1) (hN : F.coeff N = 1) (hj : 0 < j) (hjN : 2*j < N)
    (hd : d ≠ 0) (hgap : F.coeff (N-j) - F.coeff j = 9*d) :
    43 ≤ (F * Polynomial.reflect N F).coeff N := by
  rw [middle_eq_sum_squares hF]
  let indices : Finset ℕ := {0, N, j, N-j}
  have hsub : indices ⊆ range (N+1) := by
    intro i hi
    simp only [indices, mem_insert, mem_singleton] at hi
    rcases hi with h | h | h | h <;> simp only [mem_range] <;> omega
  have hsum : (∑ i ∈ indices, F.coeff i ^ 2) ≤ ∑ i ∈ range (N+1), F.coeff i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (F.coeff i))
  have hJ : j ≠ N-j := by omega
  have hNj : N ≠ j := by omega
  have hNk : N ≠ N-j := by omega
  have h0N : 0 ≠ N := by omega
  have h0j : 0 ≠ j := by omega
  have h0k : 0 ≠ N-j := by omega
  simp [indices, hJ, hNj, hNk, h0N, h0j, h0k, h0, hN] at hsum
  have hpair := squared_gap hd hgap
  omega

end PalindromeProgressions

namespace PalindromeProgressions
open Polynomial
noncomputable section

def term (A D : ℤ[X]) (i : ℕ) : ℤ[X] := A + C (i : ℤ) * D

def firstThree (A D : ℤ[X]) : ℤ[X] :=
  term A D 0 * term A D 1 * term A D 2

def lastThree (A D : ℤ[X]) : ℤ[X] :=
  term A D 3 * term A D 4 * term A D 5

private theorem zero_of_term {A D : ℤ[X]} (hA : A.coeff 0 = 1) (hD : D.coeff 0 = 0)
    (i : ℕ) : (term A D i).coeff 0 = 1 := by simp [term, hA, hD]

private theorem coeff_at_first (D B : ℤ[X]) :
    (D*B).coeff D.natTrailingDegree = D.coeff D.natTrailingDegree * B.coeff 0 := by
  let j := D.natTrailingDegree
  obtain ⟨Q,hQ⟩ : (X : ℤ[X])^j ∣ D := X_pow_dvd_iff.mpr (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  change (D*B).coeff j = D.coeff j * B.coeff 0
  rw [hQ,mul_assoc]
  simp only [coeff_X_pow_mul',le_refl,if_true,Nat.sub_self,mul_coeff_zero]

/-- The coefficient gap at the first nonzero term of the common difference. -/
theorem half_gap {A D : ℤ[X]} (hA : A.coeff 0 = 1) (hD : D.coeff 0 = 0) :
    (lastThree A D).coeff D.natTrailingDegree - (firstThree A D).coeff D.natTrailingDegree =
    9 * D.coeff D.natTrailingDegree := by
  have he : lastThree A D - firstThree A D = D * (9*A^2 + 45*A*D + 60*D^2) := by
    simp [lastThree,firstThree,term]
    ring
  rw [← coeff_sub,he,coeff_at_first]
  simp [pow_two, mul_coeff_zero, hA,hD]
  ring

theorem pairing_data {A D : ℤ[X]} {L : ℕ} (hA : A.coeff 0 = 1) (hD : D.coeff 0 = 0)
    (hne : D ≠ 0) (hLD : D.natDegree ≤ L) (hL : ∀ i < 3, (term A D i).natDegree ≤ L)
    (hrefl : ∀ i < 3, reflect L (term A D i) = term A D (5-i)) :
    let F := firstThree A D
    let N := 3*L
    let j := D.natTrailingDegree
    F.natDegree ≤ N ∧ reflect N F = lastThree A D ∧
    F.coeff 0 = 1 ∧ F.coeff N = 1 ∧ 0 < j ∧ 2*j < N ∧
    D.coeff j ≠ 0 ∧ F.coeff (N-j)-F.coeff j = 9 * D.coeff j := by
  dsimp only
  have hp := zero_of_term hA hD
  have h01 : (term A D 0 * term A D 1).natDegree ≤ L+L :=
    (natDegree_mul_le ..).trans (Nat.add_le_add (hL 0 (by decide)) (hL 1 (by decide)))
  have hL3 : L+L+L=3*L := by omega
  have hdeg : (firstThree A D).natDegree ≤ 3*L := by
    rw [←hL3]
    exact (natDegree_mul_le ..).trans (Nat.add_le_add h01 (hL 2 (by decide)))
  have hr : reflect (3*L) (firstThree A D) = lastThree A D := by
    rw [← hL3,firstThree,reflect_mul _ _ h01 (hL 2 (by decide)),
      reflect_mul _ _ (hL 0 (by decide)) (hL 1 (by decide)),
      hrefl 0 (by decide), hrefl 1 (by decide), hrefl 2 (by decide)]
    unfold lastThree
    norm_num
    ring
  have hjc := (coeff_natTrailingDegree_ne_zero).mpr hne
  have hj : 0 < D.natTrailingDegree := by
    by_contra! h
    rw [show D.natTrailingDegree=0 by omega,hD] at hjc
    exact hjc rfl
  have hjL := (natTrailingDegree_le_natDegree D).trans hLD
  have h0 : (firstThree A D).coeff 0 = 1 := by simp [firstThree,mul_coeff_zero,hp]
  have hlast : (lastThree A D).coeff 0 = 1 := by simp [lastThree,mul_coeff_zero,hp]
  have hN : (firstThree A D).coeff (3*L) = 1 := by
    simpa [←hr,coeff_reflect,revAt_zero] using hlast
  refine ⟨hdeg,hr,h0,hN,hj,by omega,hjc,?_⟩
  have hgap := half_gap hA hD
  rw [←hr,coeff_reflect,revAt_le (by omega)] at hgap
  exact hgap

end
end PalindromeProgressions

namespace PalindromeProgressions
open Polynomial

/-- Six distinct polynomial terms in an arithmetic progression, paired by
coefficient reversal about L and normalized to constant coefficient 1, cannot
have a carry-free decimal product. Its central coefficient is at least 43. -/
theorem six_paired_middle {A D : ℤ[X]} {L : ℕ} (hA : A.coeff 0 = 1) (hD : D.coeff 0 = 0)
    (hne : D ≠ 0) (hLD : D.natDegree ≤ L) (hL : ∀ i < 3, (term A D i).natDegree ≤ L)
    (hrefl : ∀ i < 3, reflect L (term A D i) = term A D (5-i)) :
    43 ≤ (firstThree A D * lastThree A D).coeff (3*L) := by
  obtain ⟨hf,hr,h0,hN,hj,hjN,hd,hgap⟩ := pairing_data hA hD hne hLD hL hrefl
  rw [←hr]
  exact middle_ge_43 hf h0 hN hj hjN hd hgap

end PalindromeProgressions

#print axioms PalindromeProgressions.six_paired_middle
