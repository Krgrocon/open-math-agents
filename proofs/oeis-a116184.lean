import OMAStatements.S_oeis_a116184
import Mathlib

/-! # A complete congruence classification for OEIS A116184

Alexander Adamchuk proposed the main progression and observed a prime pattern
in 2007. Volkopat formalized the progression in open-math-agents PR 16467.
Here we classify every exponent, prove the prime assertion, and determine
the smallest period and number of terms per period.
-/

namespace Harmonic37

abbrev R := ZMod 50653

def value (n : ℕ) : R :=
  ∑ i : Fin 36, ((144403552893600 / (i.val+1) : ℕ) : R)^n

def predict (n : ℕ) : Prop :=
  let r := n%36
  if r = 0 then False
  else if r = 3 then True
  else if r = 4 then n%37 = 0 ∨ n%37 = 12
  else if r%2 = 1 ∧ r ≠ 35 then n%37 = 0 ∨ n%37 = 36
  else n%1369 = 0

instance (n : ℕ) : Decidable (predict n) := by
  unfold predict
  dsimp only
  infer_instance

end Harmonic37

namespace Harmonic37

/-- Constant, linear and quadratic coefficients of twice the power sum at r+36j. -/
def coeffs : ℕ → ℕ × ℕ × ℕ
  | 0 => (72,25049,46546)
  | 1 => (30118,5476,15059)
  | 2 => (4958,4366,42439)
  | 3 => (0,0,0)
  | 4 => (9583,17797,42439)
  | 5 => (36963,21904,16428)
  | 6 => (34521,15466,15059)
  | 7 => (32856,27380,15059)
  | 8 => (4773,16687,16428)
  | 9 => (32856,36963,27380)
  | 10 => (44326,19388,38332)
  | 11 => (17797,28749,27380)
  | 12 => (4181,222,13690)
  | 13 => (10952,47915,30118)
  | 14 => (46139,34743,5476)
  | 15 => (45177,15059,10952)
  | 16 => (30340,9398,6845)
  | 17 => (19166,34225,42439)
  | 18 => (40626,481,41070)
  | 19 => (38332,32856,34225)
  | 20 => (8140,14652,0)
  | 21 => (34225,5476,32856)
  | 22 => (13579,28194,6845)
  | 23 => (34225,46546,5476)
  | 24 => (26862,34817,42439)
  | 25 => (27380,49284,10952)
  | 26 => (703,13505,38332)
  | 27 => (9583,8214,16428)
  | 28 => (2294,46953,41070)
  | 29 => (41070,16428,31487)
  | 30 => (3293,29415,12321)
  | 31 => (17797,8214,19166)
  | 32 => (18574,15762,36963)
  | 33 => (19166,2738,43808)
  | 34 => (8732,26640,35594)
  | 35 => (2701,47212,16428)
  | _ => (0,0,0)

end Harmonic37

namespace Harmonic37
open Finset

private def base (i : Fin 36) : R := ((144403552893600 / (i.val+1) : ℕ) : R)

private def delta (i : Fin 36) : R := (base i)^36-1

private theorem nilpotent : ∀ i : Fin 36, (delta i)^3=0 := by decide +kernel

private theorem power_quad {u : R} (h : (u-1)^3=0) (j : ℕ) :
    2*u^j = 2+(2*(u-1)-(u-1)^2)*(j:R)+(u-1)^2*(j:R)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,←mul_assoc,ih,Nat.cast_succ]
    linear_combination ((j:R)^2-(j:R))*h

private def calcCoeffs (r : ℕ) : R × R × R :=
  (∑ i : Fin 36, 2*(base i)^r,
   ∑ i : Fin 36, (base i)^r*(2*delta i-(delta i)^2),
   ∑ i : Fin 36, (base i)^r*(delta i)^2)

private theorem expansion (r j : ℕ) :
    2*value (r+36*j) =
      (calcCoeffs r).1 + (calcCoeffs r).2.1*(j:R) + (calcCoeffs r).2.2*(j:R)^2 := by
  change 2*(∑ i : Fin 36, (base i)^(r+36*j)) = _
  rw [Finset.mul_sum]
  simp only [calcCoeffs, Finset.sum_mul, ←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [pow_add, pow_mul]
  have h := power_quad (u:=(base i)^36) (nilpotent i) j
  dsimp [delta]
  linear_combination (base i)^r * h

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem checked_coefficients : ∀ r : Fin 36,
    calcCoeffs r = (((coeffs r).1 : R), ((coeffs r).2.1 : R), ((coeffs r).2.2 : R)) := by
  decide +kernel

theorem value_poly_zero_iff (r j : ℕ) (hr : r < 36) :
    value (r+36*j) = 0 ↔ (((coeffs r).1 : R) + ((coeffs r).2.1 : R)*(j:R) +
      ((coeffs r).2.2 : R)*(j:R)^2 = 0) := by
  have he := expansion r j
  rw [show calcCoeffs r = _ from checked_coefficients ⟨r,hr⟩] at he
  change 2*value (r+36*j) = ((coeffs r).1:R)+((coeffs r).2.1:R)*(j:R)+((coeffs r).2.2:R)*(j:R)^2 at he
  rw [←he]
  have hunit : (25327:R) * 2 = 1 := by decide +kernel
  constructor
  · intro h; rw [h,mul_zero]
  · intro h
    have ht := congrArg ((25327:R)*·) h
    simpa [←mul_assoc,hunit] using ht

end Harmonic37

namespace Harmonic37

def tablePoly (r j : ℕ) : R :=
  (coeffs r).1 + ((coeffs r).2.1 : R)*(j : R) + ((coeffs r).2.2 : R)*(j : R)^2

private theorem periodic_coeffs : ∀ r : Fin 36,
    ((coeffs r.val).2.1 : R)*1369 = 0 ∧ ((coeffs r.val).2.2 : R)*1369 = 0 := by
  decide +kernel

theorem tablePoly_period (r j : ℕ) (hr : r < 36) :
    tablePoly r j = tablePoly r (j%1369) := by
  obtain ⟨hb,hc⟩ := periodic_coeffs ⟨r,hr⟩
  change ((coeffs r).2.1 : R)*1369 = 0 at hb
  change ((coeffs r).2.2 : R)*1369 = 0 at hc
  have h : (j : R) = (j%1369 : ℕ) + (1369 : R)*(j/1369 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun x : ℕ => (x : R)) (Nat.mod_add_div j 1369).symm
  unfold tablePoly
  rw [h]
  linear_combination (j/1369 : ℕ)*hb +
    ((1369 : R)*(j/1369 : ℕ)^2 + 2*(j%1369 : ℕ)*(j/1369 : ℕ))*hc

theorem predict_period (r j : ℕ) :
    predict (r+36*j) ↔ predict (r+36*(j%1369)) := by
  have h := Nat.mod_modEq j 1369
  have h37 : (r+36*(j%1369))%37 = (r+36*j)%37 :=
    ((h.of_dvd (by decide : 37∣1369)).mul_left 36).add_left r
  have h1369 : (r+36*(j%1369))%1369 = (r+36*j)%1369 := (h.mul_left 36).add_left r
  simp only [predict, Nat.add_mul_mod_self_left, h37, h1369]

end Harmonic37

namespace Harmonic37

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_0 : ∀ j : Fin 1369, tablePoly 0 j.val = 0 ↔ predict (0+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_1 : ∀ j : Fin 1369, tablePoly 1 j.val = 0 ↔ predict (1+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_2 : ∀ j : Fin 1369, tablePoly 2 j.val = 0 ↔ predict (2+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_3 : ∀ j : Fin 1369, tablePoly 3 j.val = 0 ↔ predict (3+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_4 : ∀ j : Fin 1369, tablePoly 4 j.val = 0 ↔ predict (4+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_5 : ∀ j : Fin 1369, tablePoly 5 j.val = 0 ↔ predict (5+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_6 : ∀ j : Fin 1369, tablePoly 6 j.val = 0 ↔ predict (6+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_7 : ∀ j : Fin 1369, tablePoly 7 j.val = 0 ↔ predict (7+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_8 : ∀ j : Fin 1369, tablePoly 8 j.val = 0 ↔ predict (8+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_9 : ∀ j : Fin 1369, tablePoly 9 j.val = 0 ↔ predict (9+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_10 : ∀ j : Fin 1369, tablePoly 10 j.val = 0 ↔ predict (10+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_11 : ∀ j : Fin 1369, tablePoly 11 j.val = 0 ↔ predict (11+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_12 : ∀ j : Fin 1369, tablePoly 12 j.val = 0 ↔ predict (12+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_13 : ∀ j : Fin 1369, tablePoly 13 j.val = 0 ↔ predict (13+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_14 : ∀ j : Fin 1369, tablePoly 14 j.val = 0 ↔ predict (14+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_15 : ∀ j : Fin 1369, tablePoly 15 j.val = 0 ↔ predict (15+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_16 : ∀ j : Fin 1369, tablePoly 16 j.val = 0 ↔ predict (16+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_17 : ∀ j : Fin 1369, tablePoly 17 j.val = 0 ↔ predict (17+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_18 : ∀ j : Fin 1369, tablePoly 18 j.val = 0 ↔ predict (18+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_19 : ∀ j : Fin 1369, tablePoly 19 j.val = 0 ↔ predict (19+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_20 : ∀ j : Fin 1369, tablePoly 20 j.val = 0 ↔ predict (20+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_21 : ∀ j : Fin 1369, tablePoly 21 j.val = 0 ↔ predict (21+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_22 : ∀ j : Fin 1369, tablePoly 22 j.val = 0 ↔ predict (22+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_23 : ∀ j : Fin 1369, tablePoly 23 j.val = 0 ↔ predict (23+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_24 : ∀ j : Fin 1369, tablePoly 24 j.val = 0 ↔ predict (24+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_25 : ∀ j : Fin 1369, tablePoly 25 j.val = 0 ↔ predict (25+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_26 : ∀ j : Fin 1369, tablePoly 26 j.val = 0 ↔ predict (26+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_27 : ∀ j : Fin 1369, tablePoly 27 j.val = 0 ↔ predict (27+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_28 : ∀ j : Fin 1369, tablePoly 28 j.val = 0 ↔ predict (28+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_29 : ∀ j : Fin 1369, tablePoly 29 j.val = 0 ↔ predict (29+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_30 : ∀ j : Fin 1369, tablePoly 30 j.val = 0 ↔ predict (30+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_31 : ∀ j : Fin 1369, tablePoly 31 j.val = 0 ↔ predict (31+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_32 : ∀ j : Fin 1369, tablePoly 32 j.val = 0 ↔ predict (32+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_33 : ∀ j : Fin 1369, tablePoly 33 j.val = 0 ↔ predict (33+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_34 : ∀ j : Fin 1369, tablePoly 34 j.val = 0 ↔ predict (34+36*j.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem row_35 : ∀ j : Fin 1369, tablePoly 35 j.val = 0 ↔ predict (35+36*j.val) := by
  decide +kernel

theorem bounded_rows : ∀ (r : Fin 36) (j : Fin 1369),
    tablePoly r.val j.val = 0 ↔ predict (r.val+36*j.val) := by
  intro r
  fin_cases r
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35

end Harmonic37

namespace Harmonic37

theorem poly_class (r j : ℕ) (hr : r < 36) :
    (((coeffs r).1 : R) + ((coeffs r).2.1 : R)*(j : R) + ((coeffs r).2.2 : R)*(j : R)^2 = 0) ↔
    predict (r+36*j) := by
  change tablePoly r j = 0 ↔ _
  rw [tablePoly_period r j hr, predict_period r j]
  exact bounded_rows ⟨r,hr⟩ ⟨j%1369, Nat.mod_lt _ (by decide)⟩

end Harmonic37

namespace Harmonic37

theorem value_eq_zero_iff (n : ℕ) : value n = 0 ↔ predict n := by
  have hr := Nat.mod_lt n (by decide : 0 < 36)
  have h := (value_poly_zero_iff (n%36) (n/36) hr).trans (poly_class (n%36) (n/36) hr)
  simpa only [Nat.mod_add_div] using h

end Harmonic37

namespace Harmonic37

open Finset
open OMA.S_oeis_a116184

private def commonDen : ℕ := 144403552893600
private def scaledBase (i : Fin 36) : ℕ := commonDen / (i.val+1)
private def scaledSum (n : ℕ) : ℕ := ∑ i : Fin 36, scaledBase i ^ n

private theorem scaled_exact : ∀ i : Fin 36, scaledBase i * (i.val+1) = commonDen := by
  decide +kernel

private theorem harmonic_fin (n : ℕ) :
    H36 n = ∑ i : Fin 36, (((i.val+1 : ℕ) : ℚ)^n)⁻¹ := by
  unfold H36
  symm
  apply Finset.sum_bij (fun (i : Fin 36) _ => i.val+1)
  · intro i hi
    simp only [Finset.mem_Icc]
    have := i.isLt
    omega
  · intro i hi j hj hij
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨j-1,by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro i hi
    rfl

private theorem harmonic_fraction (n : ℕ) :
    H36 n = Rat.divInt (scaledSum n) (commonDen^n) := by
  rw [Rat.divInt_eq_div]
  push_cast
  have hd : (commonDen : ℚ) ≠ 0 := by norm_num [commonDen]
  apply (eq_div_iff (pow_ne_zero n hd)).2
  rw [harmonic_fin, Finset.sum_mul]
  simp only [scaledSum, Nat.cast_sum, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have hi0 : ((i.val+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have he : (scaledBase i : ℚ) * ((i.val+1 : ℕ) : ℚ) = (commonDen : ℚ) := by
    exact_mod_cast scaled_exact i
  rw [← he, mul_pow]
  field_simp

theorem numerator_iff (n : ℕ) :
    ((37^3 : ℕ) : ℤ) ∣ (H36 n).num ↔ value n = 0 := by
  have hd : (commonDen : ℤ)^n ≠ 0 := pow_ne_zero n (by norm_num [commonDen])
  obtain ⟨c, hnum, hden⟩ := Rat.num_den_mk hd (harmonic_fraction n)
  have hdmod : (commonDen : R)^n = (c : R)*((H36 n).den : R) := by
    simpa only [Int.cast_pow, Int.cast_natCast, Int.cast_mul] using
      congrArg (fun x : ℤ => (x : R)) hden
  have hnumod : (scaledSum n : R) = (c : R)*((H36 n).num : R) := by
    simpa only [Int.cast_natCast, Int.cast_mul] using congrArg (fun x : ℤ => (x : R)) hnum
  have hunit : IsUnit (commonDen : R) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (by decide +kernel)
  have hc : IsUnit (c : R) := isUnit_of_mul_isUnit_left (hdmod ▸ hunit.pow n)
  have hv : value n = (scaledSum n : R) := by
    simp only [scaledSum, Nat.cast_sum, Nat.cast_pow]
    rfl
  change (50653 : ℤ) ∣ (H36 n).num ↔ value n = 0
  rw [hv, hnumod]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd (H36 n).num 50653).symm.trans ?_
  exact ⟨fun h => by rw [h,mul_zero], fun h => hc.mul_left_cancel (by simpa using h)⟩

end Harmonic37

namespace Harmonic37

theorem predict_full_period : Function.Periodic predict 49284 := by
  intro n
  have h36 : (n + 49284) % 36 = n % 36 := by omega
  have h37 : (n + 49284) % 37 = n % 37 := by omega
  have h1369 : (n + 49284) % 1369 = n % 1369 := by omega
  simp only [predict, h36, h37, h1369]

private def shift (f : ℕ → Prop) (n : ℕ) := f (n + 1)

private theorem shift_apply (f : ℕ → Prop) (k n : ℕ) :
    (shift^[k] f) n = f (n + k) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift, Nat.add_assoc]

private theorem shift_iff (t : ℕ) :
    Function.IsPeriodicPt shift t predict ↔ Function.Periodic predict t := by
  change shift^[t] predict = predict ↔ _
  exact ⟨fun h n => (shift_apply _ _ _).symm.trans (congrFun h n),
    fun h => funext fun n => (shift_apply _ _ _).trans (h n)⟩

private theorem prime_factor_period {p : ℕ} (hp : p.Prime) (h : p ∣ 49284) :
    p = 2 ∨ p = 3 ∨ p = 37 := by
  have h' : p ∣ 2^2 * 3^2 * 37^2 := h
  rcases hp.dvd_mul.mp h' with hh | hh
  · rcases hp.dvd_mul.mp hh with hh | hh
    · exact Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
        (hp.dvd_of_dvd_pow hh) |>.resolve_left hp.ne_one)
    · exact Or.inr (Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
        (hp.dvd_of_dvd_pow hh) |>.resolve_left hp.ne_one))
  · exact Or.inr (Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 37)).mp
      (hp.dvd_of_dvd_pow hh) |>.resolve_left hp.ne_one))

/-- A natural number is a period exactly when it is a multiple of 49,284. -/
theorem predict_period_iff (t : ℕ) : Function.Periodic predict t ↔ 49284 ∣ t := by
  let d := Function.minimalPeriod shift predict
  have hD : d ∣ 49284 := ((shift_iff _).2 predict_full_period).minimalPeriod_dvd
  have hdiv (k : ℕ) (h : d ∣ k) : Function.Periodic predict k :=
    (shift_iff _).1 (Function.isPeriodicPt_iff_minimalPeriod_dvd.2 h)
  have heq : d = 49284 := by
    by_contra hne
    obtain ⟨e, he⟩ := hD
    have h1 : e ≠ 1 := by rintro rfl; simp at he; omega
    obtain ⟨p,hp,hh⟩ := Nat.exists_prime_and_dvd h1
    have hpd : p ∣ 49284 := he ▸ dvd_mul_of_dvd_right hh d
    obtain ⟨v,hv⟩ := hh
    rcases prime_factor_period hp hpd with rfl | rfl | rfl
    · have h2 : d ∣ 24642 := ⟨v, by rw [hv] at he; nlinarith⟩
      exact (by decide : ¬predict (3 + 24642)) ((hdiv _ h2 3).symm ▸ (by decide : predict 3))
    · have h3 : d ∣ 16428 := ⟨v, by rw [hv] at he; nlinarith⟩
      exact (by decide : ¬predict (3 + 16428)) ((hdiv _ h3 3).symm ▸ (by decide : predict 3))
    · have h37 : d ∣ 1332 := ⟨v, by rw [hv] at he; nlinarith⟩
      exact (by decide : ¬predict 1406) ((hdiv _ h37 1406) ▸ (by decide : predict (1406+1332)))
  simpa only [← heq] using ((shift_iff t).symm.trans Function.isPeriodicPt_iff_minimalPeriod_dvd)

private def residues (n : Fin 49284) : Fin 36 × Fin 1369 :=
  (⟨n.val % 36, Nat.mod_lt _ (by decide)⟩,
   ⟨n.val % 1369, Nat.mod_lt _ (by decide)⟩)

private theorem residues_bijective : Function.Bijective residues := by
  have hc : Nat.Coprime 36 1369 := by decide
  constructor
  · intro x y h
    have h1 : x.val ≡ y.val [MOD 36] := congrArg (fun z : Fin 36 × Fin 1369 => z.1.val) h
    have h2 : x.val ≡ y.val [MOD 1369] := congrArg (fun z : Fin 36 × Fin 1369 => z.2.val) h
    exact Fin.ext (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩).eq_of_lt_of_lt
      x.isLt y.isLt)
  · rintro ⟨r,s⟩
    let k := Nat.chineseRemainder hc r.val s.val
    refine ⟨⟨k, Nat.chineseRemainder_lt_mul hc _ _ (by decide) (by decide)⟩, ?_⟩
    exact Prod.ext (Fin.ext (Eq.trans k.property.1 (Nat.mod_eq_of_lt r.isLt)))
      (Fin.ext (Eq.trans k.property.2 (Nat.mod_eq_of_lt s.isLt)))

private def hit (r s : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 3 then 1
  else if r = 4 then if s%37 = 0 ∨ s%37 = 12 then 1 else 0
  else if r%2 = 1 ∧ r ≠ 35 then if s%37 = 0 ∨ s%37 = 36 then 1 else 0
  else if s = 0 then 1 else 0

private def rowSize (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 3 then 1369
  else if r = 4 then 74 else if r%2 = 1 ∧ r ≠ 35 then 74 else 1

private theorem twoResidues (z : ℕ) (hz : z = 12 ∨ z = 36) :
    (∑ s : Fin 1369, if s.val%37 = 0 ∨ s.val%37 = z then 1 else 0) = 74 := by
  let f (s : Fin 1369) : ℕ := if s.val%37 = 0 ∨ s.val%37 = z then 1 else 0
  calc
    _ = ∑ p : Fin 37 × Fin 37, f (finProdFinEquiv p) :=
      ((finProdFinEquiv (m := 37) (n := 37)).sum_comp f).symm
    _ = ∑ _ : Fin 37, ∑ b : Fin 37, if b.val = 0 ∨ b.val = z then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp [f, finProdFinEquiv, Nat.mod_eq_of_lt]
    _ = 74 := by
      have hsmall : (∑ b : Fin 37, if b.val = 0 ∨ b.val = z then 1 else 0) = 2 := by
        rcases hz with rfl | rfl <;> decide
      simp only [hsmall]
      decide

private theorem oneRow (r : ℕ) : ∑ s : Fin 1369, hit r s.val = rowSize r := by
  by_cases h0 : r = 0
  · simp [hit, rowSize, h0]
  by_cases h3 : r = 3
  · simp [hit, rowSize, h3]
  by_cases h4 : r = 4
  · subst r
    exact twoResidues 12 (.inl rfl)
  by_cases hOdd : r%2 = 1 ∧ r ≠ 35
  · simp only [hit, rowSize, if_neg h0, if_neg h3, if_neg h4, if_pos hOdd]
    exact twoResidues 36 (.inr rfl)
  · simp only [hit, rowSize, h0, h3, h4, hOdd, if_false]
    simp

/-- The number of qualifying exponents in one least period. -/
theorem predict_count : ((Finset.range 49284).filter predict).card = 2644 := by
  classical
  let g (z : Fin 36 × Fin 1369) := hit z.1.val z.2.val
  have point (i : Fin 49284) : (if predict i.val then 1 else 0) = g (residues i) := by
    have hh : (i.val % 1369) % 37 = i.val % 37 := Nat.mod_mod_of_dvd _ (by decide)
    simp only [g, residues, predict, hit, hh]
    split_ifs <;> simp_all
  calc
    _ = ∑ i ∈ Finset.range 49284, (if predict i then 1 else 0) := by
      rw [← Finset.sum_filter]; simp
    _ = ∑ i : Fin 49284, (if predict i.val then 1 else 0) :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ i : Fin 49284, g (residues i) := Finset.sum_congr rfl fun i _ => point i
    _ = ∑ z : Fin 36 × Fin 1369, g z := residues_bijective.sum_comp _
    _ = ∑ r : Fin 36, ∑ s : Fin 1369, hit r.val s.val := Fintype.sum_prod_type _
    _ = ∑ r : Fin 36, rowSize r.val := Finset.sum_congr rfl fun r _ => oneRow _
    _ = 2644 := by decide

end Harmonic37

namespace Harmonic37

open OMA.S_oeis_a116184

theorem classification (n : ℕ) : ((37^3 : ℕ) : ℤ) ∣ (H36 n).num ↔ predict n :=
  (numerator_iff n).trans (value_eq_zero_iff n)

theorem prime_criterion (p : ℕ) (hp : p.Prime) (hlarge : 37 < p) :
    ((37^3 : ℕ) : ℤ) ∣ (H36 p).num ↔ p%37 = 36 ∧ p%36 ≠ 35 := by
  have hn3 : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h
    omega
  have hn37 : ¬37 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h
    omega
  have h3 : p%3 ≠ 0 := fun h => hn3 (Nat.dvd_of_mod_eq_zero h)
  have h37 : p%37 ≠ 0 := fun h => hn37 (Nat.dvd_of_mod_eq_zero h)
  have h1369 : p%1369 ≠ 0 := fun h => hn37 (dvd_trans (by decide : 37∣1369) (Nat.dvd_of_mod_eq_zero h))
  have hodd : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hrem : p%36%2 = p%2 := Nat.mod_mod_of_dvd p (by decide : 2∣36)
  have hrem3 : p%36%3 = p%3 := Nat.mod_mod_of_dvd p (by decide : 3∣36)
  rw [classification]
  unfold predict
  by_cases hs : p%36 = 35 <;> simp [hs, show p%36 ≠ 0 by omega, show p%36 ≠ 3 by omega,
    show p%36 ≠ 4 by omega, hrem, hodd, h37, h1369]

theorem period_iff (t : ℕ) :
    Function.Periodic (fun n => ((37^3 : ℕ) : ℤ) ∣ (H36 n).num) t ↔ 49284 ∣ t := by
  have h : (fun n => ((37^3 : ℕ) : ℤ) ∣ (H36 n).num) = predict :=
    funext fun n => propext (classification n)
  rw [h]
  exact predict_period_iff t

theorem count_one_period :
    ((Finset.range 49284).filter (fun n => ((37^3 : ℕ) : ℤ) ∣ (H36 n).num)).card = 2644 := by
  have h := Finset.filter_congr (s := Finset.range 49284)
    (p := fun n => ((37^3 : ℕ) : ℤ) ∣ (H36 n).num) (q := predict)
    (fun n _ => classification n)
  exact (congrArg Finset.card h).trans predict_count

end Harmonic37

theorem OMA.solution : type_of% @OMA.S_oeis_a116184.main := by
  intro k
  apply (Harmonic37.classification _).mpr
  simp [Harmonic37.predict, Nat.add_mul_mod_self_left]
