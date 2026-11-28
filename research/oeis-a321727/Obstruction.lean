import Mathlib

/-! The residue class 1 modulo 3 cannot outnumber the residue class 2 in a permutable prefix. -/
namespace SunPrimePermutation

private theorem partner {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : p%3 = 1) (hs : (p+q+1).Prime) : q ≠ 2 ∧ (q = 3 ∨ q%3 = 2) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpodd := hp.eq_two_or_odd
  have hsodd := hs.eq_two_or_odd
  constructor
  · omega
  · by_cases h0 : q%3 = 0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    · right
      by_contra! he
      have h3 : 3 ∣ p+q+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h3
      omega

theorem residue_count_le {x : ℕ} (hx : 2 ≤ x) (f : Equiv.Perm (Fin (Nat.primeCounting x)))
    (hf : ∀ k : Fin (Nat.primeCounting x), (Nat.nth Nat.Prime k + Nat.nth Nat.Prime (f k) + 1).Prime) :
    ((Nat.primesLE x).filter (fun p => p%3 = 1)).card ≤
      ((Nat.primesLE x).filter (fun p => p%3 = 2)).card := by
  classical
  let A := (Nat.primesLE x).filter (fun p => p%3 = 1)
  let B := (Nat.primesLE x).filter (fun p => p%3 = 2)
  have key (p : A) : p.val ≤ x ∧ p.val.Prime ∧ p.val%3 = 1 := by
    obtain ⟨h,hmod⟩ := Finset.mem_filter.mp p.property
    exact ⟨(Nat.mem_primesLE.mp h).1,(Nat.mem_primesLE.mp h).2,hmod⟩
  let index (p : A) : Fin (Nat.primeCounting x) :=
    ⟨Nat.count Nat.Prime p.val,Nat.count_strict_mono (key p).2.1 (Nat.lt_succ_of_le (key p).1)⟩
  have undo (p : A) : Nat.nth Nat.Prime (index p) = p.val := Nat.nth_count (key p).2.1
  let q (p : A) := Nat.nth Nat.Prime (f (index p))
  have bounds (p : A) : q p ≤ x ∧ (q p).Prime := by
    have hlt := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x+1) (f (index p)).isLt
    exact ⟨Nat.le_of_lt_succ hlt,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  have restrict (p : A) : q p ≠ 2 ∧ (q p = 3 ∨ q p%3 = 2) := by
    apply partner (key p).2.1 (bounds p).2 (key p).2.2
    simpa only [← undo p] using hf (index p)
  let image (p : A) : B := ⟨if q p = 3 then 2 else q p, by
    obtain ⟨hnot,hmod⟩ := restrict p
    by_cases h : q p = 3
    · rw [if_pos h]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩,by decide⟩
    · rw [if_neg h]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr (bounds p),hmod.resolve_left h⟩⟩
  have inject : Function.Injective image := by
    intro p s he
    have same := congrArg Subtype.val he
    change (if q p = 3 then 2 else q p) = (if q s = 3 then 2 else q s) at same
    have hp := (restrict p).1
    have hs := (restrict s).1
    have eq : q p = q s := by split at same <;> split at same <;> omega
    have ei := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
    have e := f.injective (Fin.ext ei)
    apply Subtype.ext
    rw [← undo p,← undo s,e]
  exact Finset.card_le_card_of_injective inject

theorem no_permutation_of_race {x : ℕ} (hx : 2 ≤ x)
    (hr : ((Nat.primesLE x).filter (fun p => p%3 = 2)).card <
      ((Nat.primesLE x).filter (fun p => p%3 = 1)).card) :
    ¬ (∀ n : ℕ, 0 < n → ∃ f : Equiv.Perm (Fin n),
      ∀ k : Fin n, (Nat.nth Nat.Prime k + Nat.nth Nat.Prime (f k) + 1).Prime) := by
  intro h
  have hn : 0 < Nat.primeCounting x := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2,Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩
  obtain ⟨f,hf⟩ := h (Nat.primeCounting x) hn
  exact hr.not_ge (residue_count_le hx f hf)

theorem signed_prime_race (x : ℕ) :
    (∑ p ∈ Nat.primesLE x, if p%3 = 1 then (1:ℤ) else if p%3 = 2 then -1 else 0) =
      (((Nat.primesLE x).filter (fun p => p%3 = 1)).card :ℤ) -
      (((Nat.primesLE x).filter (fun p => p%3 = 2)).card :ℤ) := by
  calc
    _ = ∑ p ∈ Nat.primesLE x,
        ((if p%3 = 1 then (1:ℤ) else 0) - (if p%3 = 2 then (1:ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> omega
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp only [← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one]

#print axioms no_permutation_of_race
#print axioms signed_prime_race
end SunPrimePermutation
