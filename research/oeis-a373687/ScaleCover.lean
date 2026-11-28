import FiniteCover

namespace PracticalPentagonal

open PracticalComplements ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def Allowed (c : ℕ) : Prop := c = 1 ∨ c = 7 ∨ c = 11

private def Covered (n z : ℕ) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ b ≤ 5 ∧ Allowed c ∧
    5 ≤ 2^a*3^b ∧ c ≤ 5*(2^a*3^b) ∧
    (4*(2^a*3^b*c)^2)%5 = z ∧
    54*(2^a*3^b*c)^2+1+pent (5*c-1) ≤ n ∧
    n ≤ (5*(2^a*3^b*c))*σ 1 (5*(2^a*3^b*c))

/-- The divisors four times those of m and the extra divisor one. -/
theorem sigma_four_lower {m : ℕ} (hm : 0 < m) : 4*σ 1 m+1 ≤ σ 1 (4*m) := by
  let ds := m.divisors.image (fun d => 4*d)
  have h1 : 1 ∉ ds := by
    intro h
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
    omega
  have hsub : insert 1 ds ⊆ (4*m).divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left 4 (Nat.dvd_of_mem_divisors he), by positivity⟩
  have hsum : ∑ d ∈ ds, d = 4 * ∑ e ∈ m.divisors, e := by
    rw [Finset.mul_sum]
    have hinj : Function.Injective (fun d : ℕ => 4*d) := by
      intro x y hxy
      change 4*x = 4*y at hxy
      omega
    exact Finset.sum_image hinj.injOn
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => x)
    hsub (by intros; omega)
  rw [Finset.sum_insert h1, hsum] at hle
  simpa only [sigma_one_apply, Nat.add_comm] using hle

private def mass (a b c : ℕ) : ℕ :=
  (2^(a+1)-1) * (∑ i ∈ Finset.range (b+1), 3^i) * σ 1 (5*c)

private theorem mass_eq (a b c : ℕ) (hc : Allowed c) :
    σ 1 (5*(2^a*3^b*c)) = mass a b c := by
  have h3 : Nat.Coprime 3 (5*c) := by rcases hc with rfl | rfl | rfl <;> decide
  have h2 : Nat.Coprime 2 (5*c) := by rcases hc with rfl | rfl | rfl <;> decide
  have hb : Nat.Coprime 2 (3^b * (5*c)) :=
    ((by decide : Nat.Coprime 2 3).pow_right b).mul_right h2
  have hpow : σ 1 (2^a) = 2^(a+1)-1 := by
    have h := sigma_two_pow a
    rw [pow_succ']
    omega
  rw [show 5*(2^a*3^b*c) = 2^a*(3^b*(5*c)) by ring,
    isMultiplicative_sigma.map_mul_of_coprime (hb.pow_left a),
    isMultiplicative_sigma.map_mul_of_coprime (h3.pow_left b),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3), hpow]
  simp only [mass, mul_assoc]

private theorem numeric_row {a b c z l h n : ℕ}
    (cert : 1 ≤ a ∧ b ≤ 5 ∧ (c=1 ∨ c=7 ∨ c=11) ∧ 5 ≤ 2^a*3^b ∧ c ≤ 5*(2^a*3^b) ∧
      (4*(2^a*3^b*c)^2)%5 = z ∧ 54*(2^a*3^b*c)^2+1+pent (5*c-1) ≤ l ∧
      h ≤ (5*(2^a*3^b*c))*mass a b c)
    (hn : l ≤ n ∧ n ≤ h) : Covered n z := by
  obtain ⟨ha,hb,hc,hu,hcu,hs,hl,hh⟩ := cert
  rw [← mass_eq a b c hc] at hh
  exact ⟨a,b,c,ha,hb,hc,hu,hcu,hs,hl.trans hn.1,hn.2.trans hh⟩

private theorem first_one {n : ℕ} (hl : 3500000 ≤ n) (hu : n ≤ 56000015) : Covered n 1 := by
  by_cases h0 : n ≤ 5503680
  · exact numeric_row (a := 2) (b := 2) (c := 7) (l := 3430934) (h := 5503680) (by decide +kernel) (by omega)
  by_cases h1 : n ≤ 7076160
  · exact numeric_row (a := 5) (b := 2) (c := 1) (l := 4478999) (h := 7076160) (by decide +kernel) (by omega)
  by_cases h2 : n ≤ 7983360
  · exact numeric_row (a := 5) (b := 0) (c := 11) (l := 6695164) (h := 7983360) (by decide +kernel) (by omega)
  by_cases h3 : n ≤ 10886400
  · exact numeric_row (a := 1) (b := 3) (c := 7) (l := 7717454) (h := 10886400) (by decide +kernel) (by omega)
  by_cases h4 : n ≤ 16070400
  · exact numeric_row (a := 4) (b := 3) (c := 1) (l := 10077719) (h := 16070400) (by decide +kernel) (by omega)
  by_cases h5 : n ≤ 23569920
  · exact numeric_row (a := 4) (b := 1) (c := 11) (l := 15058684) (h := 23569920) (by decide +kernel) (by omega)
  by_cases h6 : n ≤ 35283600
  · exact numeric_row (a := 3) (b := 4) (c := 1) (l := 22674839) (h := 35283600) (by decide +kernel) (by omega)
  by_cases h7 : n ≤ 55598400
  · exact numeric_row (a := 3) (b := 2) (c := 11) (l := 33876604) (h := 55598400) (by decide +kernel) (by omega)
  exact numeric_row (a := 4) (b := 2) (c := 7) (l := 54869174) (h := 97493760) (by decide +kernel) (by omega)

private theorem first_four {n : ℕ} (hl : 3500000 ≤ n) (hu : n ≤ 56000015) : Covered n 4 := by
  by_cases h0 : n ≤ 3888000
  · exact numeric_row (a := 3) (b := 3) (c := 1) (l := 2519447) (h := 3888000) (by decide +kernel) (by omega)
  by_cases h1 : n ≤ 5702400
  · exact numeric_row (a := 3) (b := 1) (c := 11) (l := 3767932) (h := 5702400) (by decide +kernel) (by omega)
  by_cases h2 : n ≤ 8232840
  · exact numeric_row (a := 2) (b := 4) (c := 1) (l := 5668727) (h := 8232840) (by decide +kernel) (by omega)
  by_cases h3 : n ≤ 11750400
  · exact numeric_row (a := 7) (b := 1) (c := 1) (l := 7962647) (h := 11750400) (by decide +kernel) (by omega)
  by_cases h4 : n ≤ 12972960
  · exact numeric_row (a := 2) (b := 2) (c := 11) (l := 8472412) (h := 12972960) (by decide +kernel) (by omega)
  by_cases h5 : n ≤ 15921360
  · exact numeric_row (a := 1) (b := 5) (c := 1) (l := 12754607) (h := 15921360) (by decide +kernel) (by omega)
  by_cases h6 : n ≤ 23587200
  · exact numeric_row (a := 3) (b := 2) (c := 7) (l := 13718582) (h := 23587200) (by decide +kernel) (by omega)
  by_cases h7 : n ≤ 28529280
  · exact numeric_row (a := 6) (b := 2) (c := 1) (l := 17915927) (h := 28529280) (by decide +kernel) (by omega)
  by_cases h8 : n ≤ 32186880
  · exact numeric_row (a := 6) (b := 0) (c := 11) (l := 26767612) (h := 32186880) (by decide +kernel) (by omega)
  by_cases h9 : n ≤ 50803200
  · exact numeric_row (a := 2) (b := 3) (c := 7) (l := 30864662) (h := 50803200) (by decide +kernel) (by omega)
  exact numeric_row (a := 5) (b := 3) (c := 1) (l := 40310807) (h := 65318400) (by decide +kernel) (by omega)


private theorem covered_lift {n q z : ℕ} (h : Covered q z)
    (hlo : 16*q ≤ n) (hhi : n ≤ 16*q+15) : Covered n z := by
  obtain ⟨a,b,c,ha,hb,hc,hu,hcsize,hs,hl,hh⟩ := h
  let u := 2^a*3^b
  let s := u*c
  let m := 5*s
  change 5 ≤ u at hu
  change c ≤ 5*u at hcsize
  change (4*s^2)%5 = z at hs
  change 54*s^2+1+pent (5*c-1) ≤ q at hl
  change q ≤ m*σ 1 m at hh
  have hcpos : 0 < c := by rcases hc with rfl | rfl | rfl <;> decide
  have hm : 4 ≤ m := by
    have hp : 0 < s := Nat.mul_pos (by omega : 0 < u) hcpos
    dsimp [m]; omega
  have hu4 : 2^(a+2)*3^b = 4*u := by dsimp [u]; rw [pow_add]; ring
  have hs4 : 2^(a+2)*3^b*c = 4*s := by rw [hu4]; dsimp [s]; ring
  have hm4 : 5*(2^(a+2)*3^b*c) = 4*m := by rw [hs4]; dsimp [m]; ring
  refine ⟨a+2,b,c,by omega,hb,hc,by rw [hu4]; omega,by rw [hu4]; omega,?_,?_,?_⟩
  · rw [hs4,show 4*(4*s)^2=4*s^2+5*(12*s^2) by ring, Nat.add_mul_mod_self_left]
    exact hs
  · rw [hs4,show 54*(4*s)^2=16*(54*s^2) by ring]
    omega
  · rw [hm4]
    calc
      n ≤ 16*(m*σ 1 m)+15 := by omega
      _ ≤ 16*(m*σ 1 m)+4*m := by omega
      _ = (4*m)*(4*σ 1 m+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (sigma_four_lower (by omega))

/-- Every target in the tail is simultaneously covered for each prescribed square signature. -/
theorem scale_cover {n z : ℕ} (hn : 3500000 ≤ n) (hz : z = 1 ∨ z = 4) :
    ∃ a b c : ℕ, 1 ≤ a ∧ b ≤ 5 ∧ (c=1 ∨ c=7 ∨ c=11) ∧
      5 ≤ 2^a*3^b ∧ c ≤ 5*(2^a*3^b) ∧ (4*(2^a*3^b*c)^2)%5 = z ∧
      54*(2^a*3^b*c)^2+1+pent (5*c-1) ≤ n ∧
      n ≤ (5*(2^a*3^b*c))*σ 1 (5*(2^a*3^b*c)) ∧ practical (5*(2^a*3^b*c)) := by
  have hcover (q : ℕ) (hq : 3500000 ≤ q) : Covered q z := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases hsmall : q ≤ 56000015
      · rcases hz with rfl | rfl
        · exact first_one hq hsmall
        · exact first_four hq hsmall
      · exact covered_lift (ih (q/16) (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨a,b,c,ha,hb,hc,hu,hcu,hs,hl,hh⟩ := hcover n hn
  refine ⟨a,b,c,ha,hb,hc,hu,hcu,hs,hl,hh,?_⟩
  have htwo : 2 ≤ 2^a := (Nat.pow_le_pow_right (by decide : 0 < 2) ha : 2^1 ≤ 2^a)
  have hp := practical_base a b 3 (by decide) (by omega)
  have hp5 := practical_mul_small hp (by omega) (by decide : 0 < 5) hu
  have hcp : 0 < c := by rcases hc with rfl | rfl | rfl <;> decide
  have hpC := practical_mul_small hp5 (by positivity) hcp
    (by simpa only [Nat.mul_comm 5] using hcu)
  convert hpC using 1
  ring

#print axioms scale_cover

end PracticalPentagonal
