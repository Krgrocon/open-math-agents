import Mathlib

/-! The period lemmas below are from @connoranderson, official A330382 reduction R1.
Source at e4cb99a2ec7551ff7c6de1505245664dbcb580aa.
Three original private lemma declarations are exposed for using their conclusions. -/

namespace OMA.R_oeis_a330382_R1

theorem two_pow_modulus {m e : ℕ} : (2 : ZMod m)^e=1 ↔ m ∣ 2^e-1 := by
  have h := Nat.modEq_iff_dvd' (n:=m) (Nat.one_le_two_pow (n:=e))
  constructor
  · intro eq
    apply h.mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using eq.symm
  · intro hd
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.mpr hd).symm
    simpa using he

theorem order_mersenne (m : ℕ) (hm : 1 < m) : orderOf (2 : ZMod (2^m-1))=m := by
  apply (orderOf_eq_iff (by omega : 0 < m)).mpr
  refine ⟨two_pow_modulus.mpr dvd_rfl,?_⟩
  intro e el ep he
  have lo := Nat.pow_lt_pow_right (by decide : 1<2) el
  have eu := Nat.pow_lt_pow_right (by decide : 1<2) ep
  simp only [pow_zero] at eu
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (two_pow_modulus.mp he)

theorem order_cyclo_six (n : ℕ) (hn : 1<n) :
    orderOf (2 : ZMod ((2^n)^2-2^n+1))=6*n := by
  let x := 2^n
  let B := x^2-x+1
  change orderOf (2 : ZMod B)=6*n
  have x4 : 4≤x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2≤n)
  have x2 : 2^(2*n)=x^2 := by rw [Nat.mul_comm 2 n, pow_mul]
  have x3 : 2^(3*n)=x^3 := by rw [Nat.mul_comm 3 n, pow_mul]
  have lx : 2*x≤x^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right x (by omega : 2≤x)
  have bx : B+x=x^2+1 := by dsimp only [B]; omega
  have bb : 2<B := by omega
  have bc : B*(x+1)=x^3+1 := by
    have h := congrArg (·*(x+1)) bx
    nlinarith only [h]
  have hp : B ∣ 2^(3*n)+1 := ⟨x+1,by rw [x3]; exact bc.symm⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  push_cast at hz
  have hs : (2 : ZMod B)^(3*n) = -1 := by linear_combination hz
  have hfull : (2 : ZMod B)^(6*n)=1 := by
    rw [show 6*n=(3*n)*2 by omega,pow_mul,hs]; ring
  let o := orderOf (2 : ZMod B)
  have pord : o∣6*n := orderOf_dvd_of_pow_eq_one hfull
  have op : 0<o := Nat.pos_of_dvd_of_pos pord (by omega)
  have om : B ∣ 2^o-1 := two_pow_modulus.mp (pow_orderOf_eq_one _)
  have o3 : o ≠ 3*n := by
    intro eq
    rw [eq] at om
    have hpn : 1≤2^(3*n) := Nat.one_le_two_pow
    rw [show 2^(3*n)+1=(2^(3*n)-1)+2 by omega] at hp
    exact Nat.not_dvd_of_pos_of_lt (by decide) bb ((Nat.dvd_add_right om).mp hp)
  have o2 : o ≠ 2*n := by
    intro eq
    rw [eq,x2,show x^2-1=B+(x-2) by omega] at om
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_refl B)).mp om)
  have lower : 2*n≤o := by
    by_contra! small
    have pv := Nat.pow_le_pow_right (by decide : 0<2) (by omega : o+1≤2*n)
    rw [pow_succ,x2] at pv
    have pos := Nat.pow_lt_pow_right (by decide : 1<2) op
    simp only [pow_zero] at pos
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) om
  obtain ⟨k,hk⟩ := pord
  change o=6*n
  by_contra ne
  have hk0 : k≠0 := by intro z; simp [z] at hk; omega
  have hk1 : k≠1 := by intro z; simp [z] at hk; omega
  have hk2 : k≠2 := by intro z; rw [z] at hk; omega
  have ho := Nat.mul_le_mul_left o (by omega : 3≤k)
  omega

theorem necessary_cube_periods (n : ℕ) (hn : 2<n)
    (h : (2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2) :
    n-1 ∣ (2^n-1)^3-1 ∧ 6*n ∣ (2^n-1)^3-1 := by
  let A := 2^(n-1)-1
  let B := (2^n)^2-2^n+1
  let K := (2^n-1)^3
  have xm : 2^n=2^(n-1)*2 := by conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
  have xp : 1≤2^(n-1) := Nat.one_le_two_pow
  have x2 : 2≤2^n := by omega
  have fac : K-1=2*(A*B) := by
    have xf : (2^n-1)^3-1=(2^n-2)*((2^n)^2-2^n+1) := by
      generalize 2^n=x at *
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le x2
      simp only [Nat.add_sub_cancel_left]
      grind +ring
    have e : 2^n-2=2*A := by dsimp only [A]; omega
    change (2^n-1)^3-1=2*(A*B)
    rw [xf,e]
    exact mul_assoc _ _ _
  have K1 : 0<K := pow_pos (by omega) _
  have em : 2^K = 2^(K-1)*2 := by conv_lhs => rw [show K=K-1+1 by omega,pow_succ]
  have eh : 2^K-2=2*(2^(K-1)-1) := by have t : 1≤2^(K-1) := Nat.one_le_two_pow; omega
  change K-1 ∣ 2^K-2 at h
  rw [fac,eh] at h
  have both := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h
  have aO : orderOf (2:ZMod A)=n-1 := order_mersenne _ (by omega)
  have bO : orderOf (2:ZMod B)=6*n := order_cyclo_six n (by omega)
  rw [←aO,←bO]
  exact ⟨orderOf_dvd_of_pow_eq_one (two_pow_modulus.mpr ((dvd_mul_right A B).trans both)),
         orderOf_dvd_of_pow_eq_one (two_pow_modulus.mpr ((dvd_mul_left B A).trans both))⟩

/-- A congruence witnessed by a product at the period propagates to each multiple. -/
private theorem lift_period {p d e k c : ℕ} (base : p^e = d*k+1) (period : e ∣ c) :
    d ∣ p^c-1 := by
  obtain ⟨j,rfl⟩ := period
  have h : 1 ≡ p^e [MOD d] := by
    rw [base]
    exact Nat.ModEq.modulus_mul_add.symm
  have h' : 1 ≡ p^(e*j) [MOD d] := by simpa [pow_mul] using h.pow j
  exact h'.dvd'

/-- The two cyclotomic factors may share 3. In that case we cover an extra
factor of 3 on the Mersenne side and cancel it before using coprimality. -/
private theorem combine_mersenne_factors {a w : ℕ} (ha : a ∣ w)
    (hb : 3+6*a+4*a^2 ∣ w) (hshared : 3 ∣ a → 3*a ∣ w) :
    a*(3+6*a+4*a^2) ∣ w := by
  by_cases h : 3 ∣ a
  · obtain ⟨u,hu⟩ := h
    let b := 1+a*(2+4*u)
    have bf : 3+6*a+4*a^2 = 3*b := by dsimp [b]; rw [hu]; ring
    have cop : a.Coprime b := (Nat.coprime_add_mul_left_right a 1 _).mpr (Nat.coprime_one_right a)
    obtain ⟨k,hk⟩ := hb
    have hd : 3*a ∣ 3*(b*k) := by simpa only [hk,bf,mul_assoc] using hshared ⟨u,hu⟩
    have hd' : a ∣ k := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd)
    obtain ⟨j,hj⟩ := hd'
    exact ⟨j,by rw [hk,hj]; ring⟩
  · have cop3 : a.Coprime 3 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h).symm
    have cop : a.Coprime (3+6*a+4*a^2) := by
      rw [show 3+6*a+4*a^2=3+a*(6+4*a) by ring]
      exact (Nat.coprime_add_mul_left_right _ _ _).mpr cop3
    exact cop.mul_dvd_of_dvd_of_dvd ha hb

/-- A period certificate for the full pseudoprime divisibility with no
materialization of the power whose exponent is the cube. -/
theorem lhs_of_periods {n : ℕ} (hn : 0 < n)
    (hA : n-1 ∣ (2^n-1)^3-1)
    (hB : 6*n ∣ (2^n-1)^3-1)
    (h3 : 3 ∣ 2^(n-1)-1 → 3*(n-1) ∣ (2^n-1)^3-1) :
    (2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2 := by
  let a := 2^(n-1)-1
  let c := (2^n-1)^3-1
  have hsm : 2^(n-1) = a+1 := by dsimp [a]; have := Nat.one_le_two_pow (n := n-1); omega
  have ht : 2^n = 2*a+2 := by
    calc 2^n = 2^(n-1+1) := by congr 1; omega
         _ = 2*a+2 := by rw [pow_succ,hsm]; ring
  have hc : c = 2*(a*(3+6*a+4*a^2)) := by
    dsimp [c]; rw [ht,show 2*a+2-1 = 2*a+1 by omega]
    have h : (2*a+1)^3 = 2*(a*(3+6*a+4*a^2))+1 := by ring
    omega
  have hsmall : a ∣ 2^c-1 := lift_period (p:=2) (d:=a) (e:=n-1) (k:=1) (by simpa using hsm) hA
  have hlarge : 3+6*a+4*a^2 ∣ 2^c-1 := by
    apply lift_period (e:=6*n) (k:=(2*a+3)*(8*a^3+24*a^2+24*a+7)) _ hB
    rw [mul_comm 6,pow_mul,ht]; ring
  have hboth := combine_mersenne_factors hsmall hlarge (by
    intro ha
    obtain ⟨u,hu⟩ := ha
    apply lift_period (e:=3*(n-1)) (k:=1+a+a*u) _ (h3 ⟨u,hu⟩)
    rw [mul_comm 3,pow_mul,hsm,hu]; ring)
  have hk : (2^n-1)^3 = c+1 := by
    dsimp [c]; rw [ht,show 2*a+2-1=2*a+1 by omega]
    have h : 0 < (2*a+1)^3 := by positivity
    omega
  change c ∣ 2^((2^n-1)^3)-2
  rw [hk,pow_succ,show 2^c*2-2=2*(2^c-1) by have := Nat.one_le_two_pow (n:=c); omega]
  conv_lhs => rw [hc]
  exact Nat.mul_dvd_mul_left 2 hboth

theorem lhs_of_two_periods {n : ℕ} (hn : 0 < n)
    (hA : 3*(n-1) ∣ (2^n-1)^3-1) (hB : 6*n ∣ (2^n-1)^3-1) :
    (2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2 :=
  lhs_of_periods hn ((dvd_mul_left _ _).trans hA) hB (fun _ => hA)

private theorem not_self_dvd_two_pow_sub {m : ℕ} (hm : 1 < m) : ¬ m ∣ 2^m-1 := by
  intro hd
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp' : 2 ≤ p := hp.two_le
  have hmd := (Nat.minFac_dvd m).trans hd
  have hmz : (2 : ZMod p)^m = 1 := by
    have hx : 1 ≡ 2^m [MOD p] := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := m))).mpr hmd
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx.symm
  have hne : (2:ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : m ≠ 0)] at hmz
    exact zero_ne_one hmz
  let o := orderOf (2 : ZMod p)
  have ho : o ∣ m := orderOf_dvd_of_pow_eq_one hmz
  have ho' : o ∣ p-1 := ZMod.orderOf_dvd_card_sub_one hne
  have key : o = 1 := Nat.dvd_one.mp <| (Nat.coprime_of_lt_minFac (by omega : p-1 ≠ 0)
    (by change p-1 < p; omega)).gcd_eq_one ▸ Nat.dvd_gcd ho ho'
  have he : (2:ZMod p) = 1 := orderOf_eq_one_iff.mp key
  have hdv : p ∣ 2-1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp <|
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he.symm)
  have : p = 1 := Nat.dvd_one.mp hdv
  omega

private theorem rhs_odd {n : ℕ} (hn : 2 < n) (hr : n*(n-1) ∣ 2^n-2) : Odd n := by
  by_contra h
  have he : Even n := Nat.not_odd_iff_even.mp h
  have hm : Odd (n-1) := by obtain ⟨j,hj⟩ := he; exact ⟨j-1, by omega⟩
  have hsub : 2^n-2 = 2*(2^(n-1)-1) := by
    have hpos : 0 < 2^(n-1) := by positivity
    have hx : 2^n = 2^(n-1)*2 := by conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
    omega
  have hd := (dvd_mul_left (n-1) n).trans hr
  rw [hsub] at hd
  exact not_self_dvd_two_pow_sub (by omega : 1 < n-1) (hm.coprime_two_right.dvd_of_dvd_mul_left hd)

theorem cube_exp_factor {n : ℕ} (hn : 0 < n) :
    (2^n-1)^3-1 = (2^n-2) * ((2^n)^2-2^n+1) := by
  have hx : 2 ≤ 2^n := Nat.le_self_pow (by omega : n ≠ 0) 2
  generalize 2^n = x at *
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
  simp only [Nat.add_sub_cancel_left]
  grind +ring

theorem rhs_periods {n : ℕ} (hn : 2 < n) (hr : n*(n-1) ∣ 2^n-2) :
    3*(n-1) ∣ (2^n-1)^3-1 ∧ 6*n ∣ (2^n-1)^3-1 := by
  have ho := rhs_odd hn hr
  have hb : 3 ∣ (2^n)^2-2^n+1 := by
    obtain ⟨k,hk⟩ := ho
    have hx : 2^n ≡ 2 [MOD 3] := by
      rw [hk, pow_succ, pow_mul]
      have hc : 2^2 ≡ 1 [MOD 3] := by decide
      simpa using (hc.pow k).mul_right 2
    have hx1 : 2^n ≤ (2^n)^2 := by
      have : 1 ≤ 2^n := Nat.one_le_two_pow
      nlinarith [Nat.mul_le_mul_left (2^n) this]
    have hz : (2^n)^2-2^n+1 ≡ 0 [MOD 3] := by
      have hz0 : (2^n)^2-2^n+1 + 2^n ≡ 0+2 [MOD 3] := by
        rw [show (2^n)^2-2^n+1+2^n = (2^n)^2+1 by omega]
        exact ((hx.pow 2).add_right 1).trans (by decide)
      exact hx.add_right_cancel hz0
    exact Nat.modEq_zero_iff_dvd.mp hz
  rw [cube_exp_factor (by omega : 0 < n)]
  have hm := (dvd_mul_left (n-1) n).trans hr
  have h2m : 2*n ∣ 2^n-2 := by
    apply dvd_trans _ hr
    rw [mul_comm 2]
    obtain ⟨k,hk⟩ := ho
    exact Nat.mul_dvd_mul_left n ⟨k, by omega⟩
  constructor
  · simpa only [mul_comm 3] using Nat.mul_dvd_mul hm hb
  · convert Nat.mul_dvd_mul h2m hb using 1
    ring

private theorem seven_cube : (2 : ZMod 7)^3=1 := by decide
private theorem seven_sign : (1 : ZMod 7) ≠ -1 := by decide

private theorem B_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hcop : n.Coprime (p-1))
    (hB : p ∣ (2^n)^2-2^n+1) : p = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hg : 2^n ≤ (2^n)^2 := by
    have ha : 1 ≤ 2^n := Nat.one_le_two_pow
    nlinarith [Nat.mul_le_mul_left (2^n) ha]
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hB
  push_cast [Nat.cast_sub hg] at hcast
  let z : ZMod p := 2
  have hpoly : (z^n)^2-z^n+1 = 0 := by simpa only [z] using hcast
  have hc : z^(3*n) = -1 := by
    rw [mul_comm, pow_mul]
    linear_combination (z ^ n + 1) * hpoly
  have h6 : z^(6*n)=1 := by
    rw [show 6*n = (3*n)*2 by omega, pow_mul, hc]; ring
  have hne : z ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : 6*n ≠ 0)] at h6
    exact zero_ne_one h6
  have ho := ZMod.orderOf_dvd_card_sub_one hne
  have hd : orderOf z ∣ 6 := (hcop.symm.coprime_dvd_left ho).dvd_of_dvd_mul_right
    (orderOf_dvd_of_pow_eq_one h6)
  have hh : z^6 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have h63 : p ∣ 63 := by
    apply (Nat.modEq_iff_dvd' (by decide : 1 ≤ 64)).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    norm_num [z] at hh ⊢
    exact hh.symm
  have hfac : p ∣ 3 ∨ p ∣ 7 := by
    rcases hp.dvd_mul.mp (show p ∣ 3*3*7 from h63) with h|h
    · exact Or.inl ((hp.dvd_mul.mp h).elim id id)
    · exact Or.inr h
  rcases hfac with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
    subst p
    have hs : z^3=1 := seven_cube
    rw [pow_mul, hs, one_pow] at hc
    exact False.elim (seven_sign hc)

private theorem three_pow_pred {n e : ℕ} (ho : Odd n) (hd : 3^e ∣ n-1) :
    3^e ∣ 2^n-2 := by
  obtain ⟨t,ht⟩ := ho
  have ht' : 3^e ∣ t := by
    have hc : (3^e).Coprime 2 := (by decide : Nat.Coprime 3 2).pow_left e
    apply hc.dvd_of_dvd_mul_left
    simpa [ht] using hd
  obtain ⟨u, hu⟩ := ht'
  have hm : 4^(3^e) ≡ 1 [MOD 3^e] := pow_pow_modEq_one 3 e 1
  have hz : 2^n ≡ 2 [MOD 3^e] := by
    rw [ht, hu, pow_succ, pow_mul, pow_mul]
    simpa using (hm.pow u).mul_right 2
  exact hz.symm.dvd'

private theorem pred_of_compatible {n : ℕ} (hn : 2 < n) (ho : Odd n)
    (hm : n-1 ∣ (2^n-2)*((2^n)^2-2^n+1))
    (hc : ∀ p : ℕ, p.Prime → p ∣ n-1 → n.Coprime (p-1)) : n-1 ∣ 2^n-2 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  rcases e with _ | a
  · simp
  have hpm : p ∣ n-1 := (dvd_pow_self p (by omega : a+1 ≠ 0)).trans hpe
  by_cases hb : p ∣ (2^n)^2-2^n+1
  · have he := B_prime (by omega : 0 < n) hp (hc p hp hpm) hb
    subst p
    exact three_pow_pred ho hpe
  · have hcp := (hp.coprime_iff_not_dvd.mpr hb).pow_left (a+1)
    exact hcp.dvd_of_dvd_mul_right (hpe.trans hm)

private theorem prime_rhs_of_first_period {n : ℕ} (hn : 2 < n) (hp : n.Prime)
    (hm : n-1 ∣ (2^n-2)*((2^n)^2-2^n+1)) : n*(n-1) ∣ 2^n-2 := by
  have : Fact n.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hc : ∀ p : ℕ, p.Prime → p ∣ n-1 → n.Coprime (p-1) := by
    intro p hpr hpd
    have hle := Nat.le_of_dvd (by omega : 0 < n-1) hpd
    apply hp.coprime_iff_not_dvd.mpr
    have := hpr.two_le
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpred := pred_of_compatible hn ho hm hc
  have hself : n ∣ 2^n-2 := by
    apply Nat.ModEq.dvd'
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp
  exact (Nat.coprime_self_sub_right (by omega : 1 ≤ n)).mpr (by simp) |>.mul_dvd_of_dvd_of_dvd hself hpred

/-- Any possible power of three discarded by taking the lcm of the separate
periods is already supplied by the Mersenne factor in the cube exponent. -/
theorem period_triple_automatic {n : ℕ} (hn : 2<n)
    (hper : n-1 ∣ (2^n-1)^3-1) (hs : 3∣2^(n-1)-1) :
    3*(n-1)∣(2^n-1)^3-1 := by
  have per : orderOf (2 : ZMod 3) ∣ n-1 := orderOf_dvd_of_pow_eq_one (two_pow_modulus.mpr hs)
  have two : orderOf (2 : ZMod 3)=2 := order_mersenne 2 (by decide)
  obtain ⟨t,ht⟩ := two ▸ per
  obtain ⟨k,hk⟩ := hs
  have xn : 2^n=6*k+2 := by
    have xp : 1≤2^(n-1) := Nat.one_le_two_pow
    have xm : 2^n=2^(n-1)*2 := by conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  let b := 12*k^2+6*k+1
  have cf : (2^n-1)^3-1=3*((2^n-2)*b) := by
    rw [xn,show 6*k+2-1=6*k+1 by omega,show 6*k+2-2=6*k by omega]
    have z : (6*k+1)^3=3*((6*k)*b)+1 := by dsimp only [b]; ring
    omega
  rw [cf] at hper ⊢
  apply Nat.mul_dvd_mul_left
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e pr d
  by_cases h : p=3
  · subst p
    apply dvd_mul_of_dvd_left _ _
    have cp : (3^e).Coprime 2 := (by decide : Nat.Coprime 3 2).pow_left _
    have dt : 3^e ∣ t := cp.dvd_of_dvd_mul_left (ht ▸ d)
    obtain ⟨z,hz⟩ := dt
    have ref : 4^(3^e) ≡ 1 [MOD 3^e] := pow_pow_modEq_one 3 e 1
    have d2 : 2^n ≡ 2 [MOD 3^e] := by
      rw [show n=2*t+1 by omega,hz,pow_succ,pow_mul,pow_mul]
      simpa using (ref.pow z).mul_right 2
    exact d2.symm.dvd'
  · have cp : (p^e).Coprime 3 := ((Nat.coprime_primes pr (by decide : Nat.Prime 3)).mpr h).pow_left _
    exact cp.dvd_of_dvd_mul_left (d.trans hper)

theorem cube_iff_two_periods (n : ℕ) (hn : 2<n) :
    ((2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2 ↔
      n-1∣(2^n-1)^3-1 ∧ 6*n∣(2^n-1)^3-1) :=
  ⟨necessary_cube_periods n hn, fun h =>
    lhs_of_periods (by omega) h.1 h.2 (period_triple_automatic hn h.1)⟩

theorem odd_of_six_period {n : ℕ} (hn : 1<n) (h : 6*n ∣ (2^n-1)^3-1) : Odd n := by
  by_contra hO
  obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp hO
  have d : 4∣(2^n-1)^3-1 := (show 4∣6*n from ⟨3*t,by omega⟩).trans h
  have d0 : 4∣2^n := pow_dvd_pow 2 (by omega : 2≤n)
  have per0 := Nat.modEq_zero_iff_dvd.mpr d0
  have x := Nat.one_le_two_pow (n:=n)
  have plus : 2^n-1+1 ≡ 3+1 [MOD 4] := by
    rw [Nat.sub_add_cancel x]
    exact per0.trans (by decide)
  have pred : 2^n-1 ≡ 3 [MOD 4] := Nat.ModEq.add_right_cancel' 1 plus
  have cube : (2^n-1)^3 ≡ 3 [MOD 4] := (pred.pow 3).trans (by decide)
  have x2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)
  have cp : 1≤(2^n-1)^3 := Nat.one_le_pow _ _ (by omega)
  have wrong := (Nat.modEq_zero_iff_dvd.mpr d).add_right 1
  rw [Nat.sub_add_cancel cp] at wrong
  exact (by decide : ¬ (0+1 ≡ 3 [MOD 4])) (wrong.symm.trans cube)

theorem cube_odd_factors {n : ℕ} (hn : 2 < n) (ho : Odd n) :
    let t := 2^n-2
    let c := 1+t*(t/3+1)
    (2^n)^2-2^n+1 = 3*c ∧ t.Coprime c ∧ ¬ 3∣c ∧ ¬ 2∣c ∧ 3∣2^(n-1)-1 := by
  dsimp only
  obtain ⟨j,hj⟩ := ho
  have h4 : 4 ≡ 1 [MOD 3] := by decide
  have ha : 2^(n-1) ≡ 1 [MOD 3] := by
    rw [show n-1=2*j by omega,pow_mul]
    simpa using h4.pow j
  have hh := ha.symm.dvd'
  obtain ⟨k,hk⟩ := hh
  have hx : 2^n=6*k+2 := by
    have hy : 1 ≤ 2^(n-1) := Nat.one_le_two_pow
    have hv : 2^n = 2^(n-1)*2 := by conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    omega
  refine ⟨?_,(Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _),?_,?_,⟨k,hk⟩⟩
  all_goals rw [hx,show 6*k+2-2=6*k by omega,show 6*k/3=2*k by omega]
  · have h : (6*k+2)^2 + 1 = 3*(1+6*k*(2*k+1)) + (6*k+2) := by ring
    omega
  · rw [show 6*k*(2*k+1)=3*(2*k*(2*k+1)) by ring]
    omega
  · rw [show 6*k*(2*k+1)=2*(3*k*(2*k+1)) by ring]
    omega

theorem cube_iff_single_product {n : ℕ} (hn : 2 < n) :
    let t := 2^n-2
    let c := 1+t*(t/3+1)
    ((2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2 ↔ Odd n ∧ n*(n-1) ∣ t*c) := by
  dsimp only
  rw [cube_iff_two_periods n hn]
  let t := 2^n-2
  let c := 1+t*(t/3+1)
  have fac (ho : Odd n) : (2^n-1)^3-1 = 3*(t*c) := by
    rw [cube_exp_factor (by omega : 0<n), (cube_odd_factors hn ho).1]
    change t*(3*c)=3*(t*c)
    ring
  have cop : n.Coprime (n-1) := (Nat.coprime_self_sub_right (by omega : 1≤n)).mpr (by simp)
  constructor
  · rintro ⟨ha,hb⟩
    have ho := odd_of_six_period (by omega) hb
    obtain ⟨_,_,_,_,h3⟩ := cube_odd_factors hn ho
    have h1 := period_triple_automatic hn ha h3
    rw [fac ho] at hb h1
    have h2 : 3*n ∣ 3*(t*c) := (show 3*n ∣ 6*n from ⟨2,by ring⟩).trans hb
    exact ⟨ho,cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h2)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h1)⟩
  · rintro ⟨ho,hp⟩
    rw [fac ho]
    have hn' : n ∣ t*c := (dvd_mul_right n (n-1)).trans hp
    have hm' : n-1 ∣ t*c := (dvd_mul_left (n-1) n).trans hp
    have he : 2 ∣ t := by
      have hh : 2 ∣ 2^n := dvd_pow_self _ (by omega)
      exact Nat.dvd_sub hh dvd_rfl
    have tw : 2*n ∣ t*c := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left he _) hn'
    exact ⟨dvd_mul_of_dvd_right hm' _,by convert Nat.mul_dvd_mul_left 3 tw using 1; ring⟩

theorem cube_exception {n : ℕ} (hn : 2<n) (hl : (2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2)
    (hr : ¬ n*(n-1) ∣ 2^n-2) :
    let t := 2^n-2
    let c := 1+t*(t/3+1)
    ∃ p : ℕ, p.Prime ∧ 3<p ∧ p ∣ n*(n-1) ∧ p∣c ∧ p∣(2^n)^2-2^n+1 := by
  obtain ⟨ho,hprod⟩ := (cube_iff_single_product hn).mp hl
  let t := 2^n-2
  let c := 1+t*(t/3+1)
  obtain ⟨hfac,_,h3,h2,_⟩ := cube_odd_factors hn ho
  have hc : ¬ (n*(n-1)).Coprime c := fun h => hr (h.dvd_of_dvd_mul_right hprod)
  obtain ⟨p,hp,hm,hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hbig : 3<p := by
    have hp2 := hp.two_le
    by_contra! h
    obtain hp'|hp' : p=2 ∨ p=3 := by omega
    · subst p; exact h2 hpc
    · subst p; exact h3 hpc
  exact ⟨p,hp,hbig,hm,hpc,hfac ▸ dvd_mul_of_dvd_right hpc 3⟩

theorem counterexample_iff {n : ℕ} (hn : 2<n) :
    let t := 2^n-2
    let c := 1+t*(t/3+1)
    (((2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2) ∧ ¬n*(n-1)∣t ↔
      Odd n ∧ n*(n-1)∣t*c ∧ ∃ p : ℕ, p.Prime ∧ 3<p ∧ p∣n*(n-1) ∧ p∣c) := by
  dsimp only
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨ho,hdiv⟩ := (cube_iff_single_product hn).mp hl
    obtain ⟨p,hp,hbig,hprod,hc,_⟩ := cube_exception hn hl hr
    exact ⟨ho,hdiv,p,hp,hbig,hprod,hc⟩
  · rintro ⟨ho,hdiv,p,hp,_,hprod,hc⟩
    refine ⟨(cube_iff_single_product hn).mpr ⟨ho,hdiv⟩,?_⟩
    intro h
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (cube_odd_factors hn ho).2.1 (hprod.trans h) hc)

private theorem seven_period_certificate : (2 : ZMod 7)^3=1 := by decide

theorem cyclo_prime_orders {p n : ℕ} (hn : 0<n) (hp : p.Prime) (big : 3<p)
    (hB : p ∣ (2^n)^2-2^n+1) :
    orderOf ((2 : ZMod p)^n)=6 ∧
    ∃ d : ℕ, 1<d ∧ d∣n ∧ orderOf (2 : ZMod p)=6*d ∧ (n/d).Coprime 6 := by
  have : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := 2
  let x := z^n
  have nz (u : ℕ) (up : 0<u) (ult : u<p) : (u:ZMod p)≠0 :=
    fun h => Nat.not_dvd_of_pos_of_lt up ult ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have nz2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have nz3 : (3:ZMod p)≠0 := nz 3 (by decide) big
  have xl : 2^n≤(2^n)^2 := by
    have j := Nat.mul_le_mul_left (2^n) (Nat.one_le_two_pow (n:=n))
    simpa only [mul_one,pow_two] using j
  have poly := (ZMod.natCast_eq_zero_iff _ _).mpr hB
  push_cast [Nat.cast_sub xl] at poly
  change x^2-x+1=0 at poly
  have sign : x^3 = -1 := by linear_combination (x+1)*poly
  have six : x^6=1 := by rw [show 6=3*2 by decide,pow_mul,sign]; ring
  have non3 : x^3≠1 := by
    intro h
    apply nz2
    linear_combination sign-h
  have non2 : x^2≠1 := by
    intro h
    have z2 : x=2 := by linear_combination h-poly
    rw [z2] at h
    apply nz3
    linear_combination h
  have hx : orderOf x=6 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) six
    intro q hq hd
    rcases hq.dvd_mul.mp (show q∣2*3 from hd) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp h
      subst q
      exact non3
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h
      subst q
      exact non2
  let o := orderOf z
  let d := o.gcd n
  have dp : 0<d := Nat.gcd_pos_of_pos_right _ hn
  have od : o/d=6 := (orderOf_pow' z hn.ne').symm.trans hx
  have eq : o=6*d := by rw [←od]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left o n)).symm
  have ex : d≠1 := by
    intro one
    have o6 : o=6 := by simpa [one] using eq
    have hh := pow_orderOf_eq_one z
    change z^o=1 at hh
    rw [o6] at hh
    have dv : p ∣ 63 := by
      apply (Nat.modEq_iff_dvd' (by decide : 1≤64)).mp
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      norm_num [z] at hh ⊢
      exact hh.symm
    have p7 : p=7 := by
      rcases hp.dvd_mul.mp (show p∣9*7 from dv) with h|h
      · rcases hp.dvd_mul.mp (show p∣3*3 from h) with h|h <;>
          exact False.elim (Nat.not_dvd_of_pos_of_lt (by decide) big h)
      · exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
    subst p
    have h3 : (2:ZMod 7)^3=1 := seven_period_certificate
    have d3 := orderOf_dvd_of_pow_eq_one h3
    change o∣3 at d3
    rw [o6] at d3
    exact (by decide : ¬ 6∣3) d3
  refine ⟨hx,d,by omega,Nat.gcd_dvd_right _ _,eq,?_⟩
  rw [←od]
  exact (Nat.coprime_div_gcd_div_gcd dp).symm

theorem cyclo_prime_forces_smaller {p n : ℕ} (hn : 0<n) (hp : p.Prime) (big : 3<p)
    (hB : p ∣ (2^n)^2-2^n+1) : ∃ q : ℕ, q.Prime ∧ q∣n ∧ 6*q∣p-1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,d,dl,dn,od,_⟩ := cyclo_prime_orders hn hp big hB
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have nz : (2:ZMod p)≠0 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0<2)
    (by omega : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hd := ZMod.orderOf_dvd_card_sub_one nz
  rw [od] at hd
  exact ⟨q,qp,qd.trans dn,(Nat.mul_dvd_mul_left 6 qd).trans hd⟩

/-- Over the prime field, a block of length p in the exponent reduces to one.
The shift is arbitrary, covering both prime divisors of n and of n−1. -/
theorem cyclo_prime_cofactor {p : ℕ} (hp : p.Prime) (r j : ℕ) :
    p ∣ (2^(p*r+j))^2-2^(p*r+j)+1 ↔ p ∣ (2^(r+j))^2-2^(r+j)+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have cast_test (k : ℕ) : p ∣ (2^k)^2-2^k+1 ↔ ((2:ZMod p)^k)^2-(2:ZMod p)^k+1=0 := by
    have le : 2^k≤(2^k)^2 := by
      simpa only [pow_two,mul_one] using Nat.mul_le_mul_left (2^k) (Nat.one_le_two_pow (n:=k))
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub le]
    rfl
  have power : (2:ZMod p)^(p*r+j)=(2:ZMod p)^(r+j) := by
    rw [pow_add,pow_add,pow_mul,ZMod.pow_card]
  rw [cast_test,cast_test,power]

theorem not_nine_of_six_period {n : ℕ} (hn : 1<n) (h : 6*n ∣ (2^n-1)^3-1) : ¬9∣n := by
  intro d9
  obtain ⟨u,hu⟩ := d9
  obtain ⟨v,hv⟩ := odd_of_six_period hn h
  have en : n=18*(u/2)+9 := by omega
  have eq : 2^n ≡ 26 [MOD 27] := by
    rw [en,pow_add,pow_mul]
    have a : 2^18 ≡ 1 [MOD 27] := by decide
    have b : 2^9 ≡ 26 [MOD 27] := by decide
    simpa using (a.pow (u/2)).mul b
  have xp := Nat.one_le_two_pow (n:=n)
  have ce := Nat.ModEq.add_right_cancel' 1 (show 2^n-1+1 ≡ 25+1 [MOD 27] by
    rw [Nat.sub_add_cancel xp]
    exact eq)
  have cu : (2^n-1)^3 ≡ 19 [MOD 27] := (ce.pow 3).trans (by decide)
  have dv : 27∣(2^n-1)^3-1 := (show 27∣6*n from ⟨2*u,by omega⟩).trans h
  have x2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)
  have cp : 1≤(2^n-1)^3 := Nat.one_le_pow _ _ (by omega)
  have wrong := (Nat.modEq_zero_iff_dvd.mpr dv).add_right 1
  rw [Nat.sub_add_cancel cp] at wrong
  exact (by decide : ¬ (0+1 ≡ 19 [MOD 27])) (wrong.symm.trans cu)

theorem cyclo_prime_mod_twentyfour {n p : ℕ} (odd : Odd n) (hp : p.Prime) (big : 3<p)
    (hB : p∣(2^n)^2-2^n+1) : p%24=1 ∨ p%24=19 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := odd
  have hn : 0<n := by omega
  obtain ⟨q,_,_,div⟩ := cyclo_prime_forces_smaller hn hp big hB
  have d6 : 6∣p-1 := (dvd_mul_right 6 q).trans div
  have xl : 2^n≤(2^n)^2 := by
    simpa only [pow_two,mul_one] using Nat.mul_le_mul_left (2^n) (Nat.one_le_two_pow (n:=n))
  have poly := (ZMod.natCast_eq_zero_iff _ _).mpr hB
  push_cast [Nat.cast_sub xl] at poly
  have sign : (2:ZMod p)^(3*n) = -1 := by
    rw [mul_comm 3 n,pow_mul]
    linear_combination ((2:ZMod p)^n+1)*poly
  have square : IsSquare (-2:ZMod p) := by
    refine ⟨(2:ZMod p)^(3*k+2),?_⟩
    rw [←pow_add,show 3*k+2+(3*k+2)=3*n+1 by omega,pow_succ,sign]
    ring
  have classes := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  omega

/-- Both periods force n≡3 mod 4: the cube predecessor is 2 modulo 4. -/
theorem candidate_mod_four {n : ℕ} (hn : 2 < n)
    (hm : n-1 ∣ (2^n-1)^3-1) (h6 : 6*n ∣ (2^n-1)^3-1) : n % 4 = 3 := by
  have hd : 4 ∣ 2^n := pow_dvd_pow 2 (by omega : 2≤n)
  have x := Nat.one_le_two_pow (n:=n)
  have step : 2^n-1+1 ≡ 3+1 [MOD 4] := by
    rw [Nat.sub_add_cancel x]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (by decide)
  have three := ((step.add_right_cancel' 1).pow 3).trans (by decide : 3^3 ≡ 3 [MOD 4])
  have hlarge : 1 ≤ (2^n-1)^3 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)
    exact Nat.one_le_pow _ _ (by omega)
  have nofour : ¬4 ∣ (2^n-1)^3-1 := fun h =>
    (by decide : ¬(1 ≡ 3 [MOD 4])) (((Nat.modEq_iff_dvd' hlarge).mpr h).trans three)
  have h1 : ¬4 ∣ n-1 := fun h => nofour (h.trans hm)
  have h2 : ¬4 ∣ 6*n := fun h => nofour (h.trans h6)
  omega


end OMA.R_oeis_a330382_R1

namespace PrimeCubeCriterion
open OMA.R_oeis_a330382_R1

/-- The least prime dividing the odd product n(n-1)/2 has to be 3. -/
theorem passes_mod_three {n : ℕ} (hn : 2 < n)
    (hl : (2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2) : n % 3 ≠ 2 := by
  obtain ⟨hpred,hsix⟩ := necessary_cube_periods n hn hl
  have hfour := candidate_mod_four hn hpred hsix
  let m := (n-1)/2
  have hn' : n = 2*m+1 := by dsimp [m]; omega
  have hmOdd : m%2=1 := by dsimp [m]; omega
  have hmPos : 0 < m := by omega
  let r := (n*m).minFac
  have hr : r.Prime := Nat.minFac_prime (by nlinarith)
  have hd : r ∣ n*m := Nat.minFac_dvd _
  have least {q : ℕ} (hq : q.Prime) (hq' : q ∣ n*m) : r ≤ q :=
    Nat.minFac_le_of_dvd hq.two_le hq'
  intro hn3
  have hbig : 3 < r := by
    have hr2 := hr.two_le
    by_contra! h
    have hv : r=2 ∨ r=3 := by omega
    rcases hr.dvd_mul.mp hd with h|h <;> rcases hv with h'|h' <;> rw [h'] at h <;> omega
  have hH : r ∣ (2^n-1)^3-1 := by
    rcases hr.dvd_mul.mp hd with h|h
    · exact h.trans ((dvd_mul_left n 6).trans hsix)
    · have hm : m ∣ n-1 := ⟨2,by omega⟩
      exact h.trans (hm.trans hpred)
  rw [cube_exp_factor (by omega : 0 < n)] at hH
  rcases hr.dvd_mul.mp hH with hgood|hbad
  · have hpow : 2^n-2=2*(2^(n-1)-1) := by
      have eq : 2^n=2^(n-1)*2 := by conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
      have := Nat.one_le_two_pow (n:=n-1)
      omega
    rw [hpow] at hgood
    have hdiv := (hr.dvd_mul.mp hgood).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hpow4 : (4 : ZMod r)^m = 1 := by
      have hz := (two_pow_modulus (m:=r) (e:=n-1)).mpr hdiv
      rw [show n-1=2*m by omega, pow_mul] at hz
      convert hz using 2 <;> norm_num
    letI : Fact r.Prime := ⟨hr⟩
    have hne : (4 : ZMod r)≠0 := by
      intro hz
      have hd4 : r ∣ 4 := (ZMod.natCast_eq_zero_iff 4 r).mp (by simpa using hz)
      have := Nat.le_of_dvd (by decide : 0 < 4) hd4
      have hn4 : r ≠ 4 := by intro e; rw [e] at hr; exact (by decide : ¬ Nat.Prime 4) hr
      omega
    have ho := ZMod.orderOf_dvd_card_sub_one hne
    have hmord := orderOf_dvd_of_pow_eq_one hpow4
    by_cases hunit : orderOf (4 : ZMod r)=1
    · have hv := orderOf_eq_one_iff.mp hunit
      have hh : (2 : ZMod r)^2=1 := by convert hv using 1 <;> norm_num
      have hd3 := (two_pow_modulus (m:=r) (e:=2)).mp hh
      have : r ≤ 3 := Nat.le_of_dvd (by decide) hd3
      omega
    · obtain ⟨q,hq,hqo⟩ := Nat.exists_prime_and_dvd hunit
      have hmin := least hq ((hqo.trans hmord).trans (dvd_mul_left m n))
      have hsmall := Nat.le_of_dvd (by omega : 0 < r-1) (hqo.trans ho)
      omega
  · obtain ⟨q,hq,hqn,hqr⟩ := cyclo_prime_forces_smaller (by omega) hr hbig hbad
    have hmin := least hq (hqn.trans (dvd_mul_right n m))
    have hsmall := Nat.le_of_dvd (by omega : 0 < r-1) hqr
    have := hq.two_le
    omega

private theorem cube_pred (p : ℕ) (hp : 0 < p) :
    p^3-1=(p-1)*(p^2+p+1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  rw [Nat.succ_eq_add_one,show (a+1)^3 = a*((a+1)^2+(a+1)+1)+1 by ring]
  simp

/-- In the exceptional cyclotomic branch the predecessor cannot supply the prime. -/
private theorem no_geometric_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlarge : 3 < r) (hord : 6*p ∣ r-1) (hmod : p%3 ≠ 2) :
    ¬r ∣ p^2+p+1 := by
  obtain ⟨a,ha⟩ := hord
  have hpe := hp.two_le
  have haPositive : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha; omega
  have hr' : r=6*p*a+1 := by omega
  have hpr : p+1 < r := by nlinarith [Nat.mul_le_mul_left (6*p) haPositive]
  rintro ⟨u,hu⟩
  have hres : u%p=1 := by
    have hc := congrArg (· % p) hu
    simpa [hr', Nat.add_mod, Nat.mul_mod, pow_two, Nat.mod_eq_of_lt (by omega : 1 < p)] using hc.symm
  have hle : u ≤ p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul (show p+1 ≤ r by omega) (show p+1 ≤ u by omega)]
  have hlt : u < p := by
    by_contra! h
    have heq : u=p := by omega
    simp [heq] at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  rw [hres,mul_one] at hu
  by_cases hz : p%3=0
  · have h3 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
        (Nat.dvd_of_mod_eq_zero hz)
    rw [←h3] at hu ha hr'
    omega
  · have hv : p=3*(p/3)+1 := by omega
    have hd3 : 3 ∣ r := by
      refine ⟨3*(p/3)^2+3*(p/3)+1, ?_⟩
      rw [←hu]
      generalize hbase : p/3 = b at hv ⊢
      rw [hv]
      ring
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp hd3
    omega

theorem prime_cubes (p : ℕ) (hp : p.Prime) :
    let n := p^3
    ((2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2 ↔ n*(n-1) ∣ 2^n-2) := by
  dsimp only
  have hpe := hp.two_le
  have hn : 2 < p^3 := by nlinarith [Nat.pow_le_pow_left hpe 3]
  constructor
  · intro hl
    by_contra hfail
    obtain ⟨r,hr,hbig,hd,_,hC⟩ := cube_exception hn hl hfail
    obtain ⟨q,hq,hqn,hord⟩ := cyclo_prime_forces_smaller (by omega) hr hbig hC
    have hqp : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqn)
    subst q
    have hsep := Nat.le_of_dvd (by omega : 0 < r-1) hord
    have hpr : p < r := by omega
    rcases hr.dvd_mul.mp hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)
      omega
    · rw [cube_pred p hp.pos] at h
      rcases hr.dvd_mul.mp h with hsmall|hgeom
      · have := Nat.le_of_dvd (by omega : 0 < p-1) hsmall
        omega
      · have hmod := passes_mod_three hn hl
        have hmod' : p%3≠2 := by
          intro he
          apply hmod
          rw [Nat.pow_mod,he]
        exact no_geometric_prime hp hr hbig hord hmod' hgeom
  · intro h
    obtain ⟨h₁,h₂⟩ := rhs_periods hn h
    exact lhs_of_two_periods (by omega) h₁ h₂

theorem excluded_mod_three {n : ℕ} (hn : 2 < n) (hres : n % 3 = 2) :
    (¬ ((2^n-1)^3-1 ∣ 2^((2^n-1)^3)-2)) ∧ (¬ (n*(n-1) ∣ 2^n-2)) := by
  have hl := fun h => passes_mod_three hn h hres
  refine ⟨hl, fun h => ?_⟩
  obtain ⟨h₁,h₂⟩ := rhs_periods hn h
  exact hl (lhs_of_two_periods (by omega) h₁ h₂)

#print axioms passes_mod_three
#print axioms excluded_mod_three
#print axioms prime_cubes
end PrimeCubeCriterion
