import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators

namespace PrescribedCarries396

set_option Elab.async false

/-- The precise base-p count appearing in the registered 18-cofactor reduction. -/
def carries (n p : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p (n+n)+1)).filter fun a =>
    p^a ≤ n % p^a + n % p^a).card

def offset (i p e : ℕ) : ℕ := i + (p^e-1)*p^e

theorem prescribed_local {i n p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hi : i < p) (h : n ≡ offset i p e [MOD p^(2*e)]) :
    (n-i).factorization p = e ∧ e ≤ carries n p := by
  let w := p^e
  have hw : p ≤ w := by
    simpa [w] using (Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega))
  have hiw : i < w := hi.trans_le hw
  have hwp : 0 < w := hp.pos.trans_le hw
  have hsquare : p^(2*e) = w*w := by rw [two_mul, pow_add]
  have step : (w-1)*w+w = w*w := by
    rw [← Nat.succ_mul, show (w-1).succ=w by omega]
  have hoff : offset i p e < w*w := by unfold offset; change i+(w-1)*w<w*w; omega
  have hrem : n%(w*w) = offset i p e := by
    simpa [Nat.ModEq, hsquare, Nat.mod_eq_of_lt hoff] using h
  have hexpand := Nat.mod_add_div n (w*w)
  rw [hrem] at hexpand
  change i+(w-1)*w + w*w*(n/(w*w)) = n at hexpand
  have pw : p ∣ w := by
    simpa [w] using (pow_dvd_pow p (show 1 ≤ e by omega))
  let u := w-1+w*(n/(w*w))
  have hu : 0 < u := by dsimp [u]; have := hp.two_le; omega
  have hu1 : u+1=w*(1+n/(w*w)) := by dsimp [u]; rw [Nat.mul_add,Nat.mul_one]; omega
  have pnu : ¬p ∣ u := by
    intro H
    have b : p ∣ u+1 := hu1 ▸ (dvd_mul_of_dvd_left pw _)
    have := Nat.dvd_sub b H
    simp at this
    exact hp.ne_one this
  have id : n-i=w*u := by
    apply Nat.sub_eq_of_eq_add
    rw [← hexpand]
    dsimp [u]
    ring
  constructor
  · rw [id, Nat.factorization_mul hwp.ne' hu.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd pnu, Nat.add_zero]
    exact Nat.factorization_pow_self hp
  · let δ := w-i
    have hδ : 0 < δ := Nat.sub_pos_of_lt hiw
    have hδw : δ ≤ w := Nat.sub_le _ _
    have htotal : offset i p e + δ = p^(2*e) := by
      rw [hsquare]; change i+(w-1)*w+(w-i)=w*w; omega
    have h0 : n+δ ≡ 0 [MOD p^(2*e)] := (h.add_right δ).trans
      (htotal ▸ Nat.modulus_modEq_zero)
    have hsub : Finset.Ico (e+1) (2*e+1) ⊆
        (Finset.Ico 1 (Nat.log p (n+n)+1)).filter (fun a => p^a ≤ n%p^a+n%p^a) := by
      intro a ha
      obtain ⟨ha1,ha2⟩ := Finset.mem_Ico.mp ha
      let d := p^a
      have hwd : w+w ≤ d := calc
        w+w = w*2 := by omega
        _ ≤ w*p := Nat.mul_le_mul_left _ hp.two_le
        _ = p^(e+1) := (pow_succ p e).symm
        _ ≤ d := Nat.pow_le_pow_right hp.pos ha1
      have hd : d ∣ p^(2*e) := pow_dvd_pow _ (by omega)
      have hx : n+δ ≡ 0 [MOD d] := h0.of_dvd hd
      have hz : d-δ+δ = d := Nat.sub_add_cancel (by omega)
      have hmod : n ≡ d-δ [MOD d] := Nat.ModEq.add_right_cancel' δ
        (hx.trans (by rw [hz]; exact Nat.modulus_modEq_zero.symm))
      have hrem' : n%d=d-δ := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : d-δ<d)] using hmod
      have hgood : p^a ≤ n%p^a+n%p^a := by change d ≤ n%d+n%d; omega
      have le' : p^a ≤ n+n := hgood.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
        by have := Nat.le_log_of_pow_le hp.one_lt le'; omega⟩,hgood⟩
    have count := Finset.card_le_card hsub
    simpa [carries, Nat.card_Ico, two_mul] using count

#print axioms prescribed_local

end PrescribedCarries396

namespace PrescribedCarries396

set_option Elab.async false

private theorem large_crt {α : Type*} [Fintype α] (res moduli : α → ℕ)
    (hpos : ∀ a, 0 < moduli a)
    (hc : ∀ a b, a ≠ b → (moduli a).Coprime (moduli b)) (B : ℕ) :
    ∃ n, B ≤ n ∧ ∀ a, n ≡ res a [MOD moduli a] := by
  classical
  let base := Nat.chineseRemainderOfFinset res moduli Finset.univ
    (fun a _ => (hpos a).ne') (fun a _ b _ hab => hc a b hab)
  let mult := ∏ a, moduli a
  have hm : 0 < mult := Finset.prod_pos fun a _ => hpos a
  refine ⟨base.val+B*mult, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left B (show 1 ≤ mult by omega)
    simp only [Nat.mul_one] at h
    omega
  · intro a
    have hd : moduli a ∣ mult := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hd B)).trans
      (base.property a (Finset.mem_univ a))

def M : ℕ := 2431 * Nat.factorial 18

private theorem modulus_coprime {p : ℕ} (hp : p.Prime) (hb : 18 < p) : M.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro h
  have hf : ¬p ∣ Nat.factorial 18 := fun hd => (hp.dvd_factorial.mp hd).not_gt hb
  rcases hp.dvd_mul.mp h with hd | hd
  · exact hf (hd.trans (show 2431 ∣ Nat.factorial 18 by decide))
  · exact hf hd

/-- Arbitrarily far along the registered progression, any finite number of distinct
primes greater than 18 can simultaneously be assigned to chosen cofactors, with
arbitrary exact positive valuations and at least as many doubling carries. -/
theorem registered_finite {m : ℕ} (p e : Fin m → ℕ) (index : Fin m → Fin 18)
    (hp : ∀ a, (p a).Prime) (hb : ∀ a, 18 < p a)
    (huniq : Function.Injective p) (he : ∀ a, 0 < e a)
    (H : ℕ) (hH : 0 < H) (hc : ∀ a, H.Coprime (p a)) (bound : ℕ) :
    ∃ t ≥ bound, H ∣ t+1 ∧ let n := M*(t+1)-1
                 ∀ a, let q := M/((index a).val+1)*(t+1)-1
                      p a ∈ q.primeFactors ∧ q.factorization (p a) = e a ∧
                      e a ≤ carries n (p a) := by
  classical
  let moduli : Option (Fin m) → ℕ
    | none => M*H
    | some a => p a ^ (2*e a)
  let res : Option (Fin m) → ℕ
    | none => M*H-1
    | some a => offset (index a) (p a) (e a)
  have hM : 18 < M := by decide
  have hMH : 0 < M*H := Nat.mul_pos (by omega) hH
  have hmod : ∀ x, 0 < moduli x := by
    intro x
    cases x with
    | none => exact hMH
    | some a => exact pow_pos (hp a).pos _
  have co : ∀ x y, x ≠ y → (moduli x).Coprime (moduli y) := by
    rintro (_|a) (_|b) h
    · exact (h rfl).elim
    · exact ((modulus_coprime (hp b) (hb b)).mul_left (hc b)).pow_right _
    · exact (((modulus_coprime (hp a) (hb a)).mul_left (hc a)).pow_right _).symm
    · apply ((Nat.coprime_primes (hp a) (hp b)).mpr ?_).pow
      exact fun heq => h (congrArg some (huniq heq))
  obtain ⟨n,hn,hcrt⟩ := large_crt res moduli hmod co (M*(bound+2))
  have hbase : n ≡ M*H-1 [MOD M*H] := hcrt none
  have hdiv : M*H ∣ n+1 := Nat.modEq_zero_iff_dvd.mp ((hbase.add_right 1).trans
    (by rw [Nat.sub_add_cancel hMH]; exact Nat.modulus_modEq_zero))
  obtain ⟨k,hk⟩ := hdiv
  let z := H*k
  have hz : n+1 = M*z := hk.trans (Nat.mul_assoc _ _ _)
  have hzlow : bound+2 ≤ z := by
    exact Nat.le_of_mul_le_mul_left (show M*(bound+2) ≤ M*z by omega) (by omega)
  have hz1 : z-1+1=z := by omega
  refine ⟨z-1,by omega,by rw [hz1]; exact dvd_mul_right H k,?_⟩
  simp only [hz1, ←hz, Nat.add_sub_cancel]
  intro a
  let i : ℕ := (index a).val
  have hi : i < 18 := (index a).isLt
  have hit : i+1 < p a := by have := hb a; omega
  have hl := prescribed_local (i := i) (hp a) (he a) (by omega) (hcrt (some a))
  have hfac : i+1 ∣ M := (Nat.dvd_factorial (by omega : 0<i+1) (by omega : i+1≤18)).trans
    (dvd_mul_left (Nat.factorial 18) 2431)
  let Q := (M/(i+1))*z-1
  change p a ∈ Q.primeFactors ∧ Q.factorization (p a)=e a ∧ e a ≤ carries n (p a)
  have hmul : ((M/(i+1))*z)*(i+1)=n+1 := calc
    _ = ((M/(i+1))*(i+1))*z := by ring
    _ = n+1 := by rw [Nat.div_mul_cancel hfac, ←hz]
  have hpos : 0 < (M/(i+1))*z := by
    by_contra! h
    rw [show (M/(i+1))*z=0 by omega, Nat.zero_mul] at hmul
    omega
  have hlink : Q*(i+1)+(i+1)=n+1 := by
    rw [←Nat.succ_mul]
    change (((M/(i+1))*z-1)+1)*(i+1)=n+1
    rwa [Nat.sub_add_cancel hpos]
  have hqi : Q*(i+1)=n-i := by omega
  have hnlarge : 18 ≤ n := by
    have htwo : M*1 ≤ M*(bound+2) := Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_one] at htwo
    omega
  have hq : Q ≠ 0 := by intro hzero; rw [hzero, Nat.zero_mul] at hqi; omega
  have jn : ¬p a ∣ i+1 := fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hit
  have fac := hl.1
  rw [←hqi, Nat.factorization_mul hq (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd jn, Nat.add_zero] at fac
  have divq : p a ∣ Q := by
    by_contra h0
    rw [Nat.factorization_eq_zero_of_not_dvd h0] at fac
    have := he a
    omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp a,divq,hq⟩,fac,hl.2⟩

#print axioms registered_finite

end PrescribedCarries396

namespace PrescribedCarries396

set_option Elab.async false

private def Q (t i : ℕ) := M/(i+1)*(t+1)-1

private theorem succ_Q {i : ℕ} (hi : i < 18) (t : ℕ) :
    Q t i+1=M/(i+1)*(t+1) := by
  change (M/(i+1)*(t+1)-1)+1=_
  apply Nat.sub_add_cancel
  have hm : 18 < M := by decide
  exact Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (by omega)

private theorem divides_signature {t i r : ℕ} (hi : i < 18) (hr : r ∣ Q t i) :
    M*(t+1) ≡ i+1 [MOD r] := by
  have hd : i+1 ∣ M := (Nat.dvd_factorial (by omega : 0<i+1) (by omega : i+1≤18)).trans
    (dvd_mul_left (Nat.factorial 18) 2431)
  have eq : (Q t i+1)*(i+1)=M*(t+1) := calc
    _ = ((M/(i+1))*(i+1))*(t+1) := by rw [succ_Q hi]; ring
    _ = _ := by rw [Nat.div_mul_cancel hd]
  rw [←eq]
  simpa using ((Nat.modEq_zero_iff_dvd.mpr hr).add_right 1).mul_right (i+1)

/-- The registered factorization inequality holds simultaneously for every prime
at most B, and for every member of an arbitrary prescribed finite prime family.
Each prescribed prime really occurs, with its chosen exact positive valuation. -/
theorem finite_prime_window {m : ℕ} (p e : Fin m → ℕ) (index : Fin m → Fin 18)
    (hp : ∀ a, (p a).Prime) (hb : ∀ a, 18 < p a)
    (huniq : Function.Injective p) (he : ∀ a, 0 < e a) (B lower : ℕ) :
    ∃ t ≥ lower, let n := M*(t+1)-1
      (∀ a, let q := M/((index a).val+1)*(t+1)-1
            p a ∈ q.primeFactors ∧ q.factorization (p a) = e a) ∧
      ∀ i ∈ Finset.range 18, let q := M/(i+1)*(t+1)-1
         ∀ r ∈ q.primeFactors, (r ≤ B ∨ ∃ a, p a = r) →
          q.factorization r ≤ ((Finset.Ico 1 (Nat.log r (n+n)+1)).filter
            fun a => r^a ≤ n%r^a+n%r^a).card := by
  classical
  let ps := (Finset.range (B+1)).filter (fun r => r.Prime ∧ ∀ a, p a ≠ r)
  let H := ∏ r ∈ ps, r
  have hpos : 0 < H := Finset.prod_pos fun r hr => (Finset.mem_filter.mp hr).2.1.pos
  have hcop : ∀ a, H.Coprime (p a) := by
    intro a
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have hh := (Finset.mem_filter.mp hr).2
    exact (Nat.coprime_primes hh.1 (hp a)).mpr (hh.2 a).symm
  obtain ⟨t,ht,htH, hall⟩ := registered_finite p e index hp hb huniq he H hpos hcop lower
  refine ⟨t,ht,fun a => ⟨(hall a).1,(hall a).2.1⟩,?_⟩
  intro i hi
  dsimp only
  intro r hmem covered
  obtain ⟨hr,hrq,_⟩ := Nat.mem_primeFactors.mp hmem
  have hi' := Finset.mem_range.mp hi
  by_cases hgiven : ∃ a, p a = r
  · obtain ⟨a,rfl⟩ := hgiven
    have hsig := (divides_signature hi' hrq).symm.trans
      (divides_signature (index a).isLt (Nat.mem_primeFactors.mp (hall a).1).2.1)
    have hb' := hb a
    have hleft : i+1 < p a := by omega
    have hright : (index a).val+1 < p a := by have := (index a).isLt; omega
    have j : i+1=(index a).val+1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright] using hsig
    rw [show i=(index a).val by omega]
    exact (hall a).2.1.le.trans (hall a).2.2
  · have hsmall := covered.resolve_right hgiven
    have hmem' : r∈ps := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hr,fun a heq => hgiven ⟨a,heq⟩⟩
    have hfac : r ∣ H := Finset.dvd_prod_of_mem (fun r : ℕ => r) hmem'
    have both : r ∣ Q t i+1 := by
      rw [succ_Q hi']
      exact dvd_mul_of_dvd_right (hfac.trans htH) _
    have contra := Nat.dvd_sub both hrq
    change r ∣ Q t i+1-Q t i at contra
    have hr1 : r=1 := by simpa using contra
    exact (hr.ne_one hr1).elim

#print axioms finite_prime_window

end PrescribedCarries396
