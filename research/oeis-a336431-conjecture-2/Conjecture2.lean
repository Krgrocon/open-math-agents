import CatalogTriage.A336431.Witnesses

namespace SunPentagonal

open PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

private def record (n : ℕ) : ℕ :=
  (packed ((n-1)/64) >>> (18*((n-1)%64))) % 2^18

private def expOf (w : ℕ) := w%16
private def multOf (w : ℕ) := (w/16)%128
private def indexOf (w : ℕ) : ℤ := (w/2048 : ℕ)-50

private def valid (n : ℕ) : Bool :=
  let w := record n
  let e := expOf w
  let j := multOf w
  decide (0 < j ∧ j ≤ 2*2^e ∧ (n:ℤ) = (2^e*j : ℕ) + pent (indexOf w))

private theorem from_record {n : ℕ} (h : valid n = true) : Represented n := by
  let w := record n
  let e := expOf w
  let j := multOf w
  obtain ⟨hpos,hj,hn⟩ : 0 < j ∧ j ≤ 2*2^e ∧ (n:ℤ) = (2^e*j : ℕ) + pent (indexOf w) :=
    of_decide_eq_true h
  have hpr : practical (2^e) := by simpa using practical_base e 0 2 Nat.prime_two (by
    have : 0 < 2^e := pow_pos (by decide) _
    omega)
  refine ⟨2^e*j,by positivity, practical_mul_sigma hpr (by positivity) hpos ?_,indexOf w,hn⟩
  rwa [sigma_two_pow]

set_option maxRecDepth 8192 in
private theorem small_checks : ∀ b : Fin 55, ∀ i : Fin 64,
    64*b.val+i.val+1 ≤ 3480 → valid (64*b.val+i.val+1) = true := by decide +kernel

private theorem small {n : ℕ} (hn : 0 < n) (h : n ≤ 3480) : Represented n := by
  let b : Fin 55 := ⟨(n-1)/64,by omega⟩
  let i : Fin 64 := ⟨(n-1)%64, Nat.mod_lt _ (by decide)⟩
  have he : 64*b.val+i.val+1=n := by dsimp [b,i]; omega
  exact from_record (he ▸ small_checks b i (by omega))

/-- Zhi-Wei Sun's Conjecture 2 in OEIS A336431, with unrestricted integer index. -/
theorem conjecture_two (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ practical t ∧ ∃ k : ℤ, (n:ℤ) = t + k*(3*k-1)/2 := by
  by_cases h : n ≤ 3480
  · exact small hn h
  · exact row_represents (row_of_large n (by omega))

end SunPentagonal

#print axioms SunPentagonal.conjecture_two
