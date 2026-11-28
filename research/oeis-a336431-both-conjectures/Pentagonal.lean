import Mathlib

namespace PracticalComplements

/-- The subset-sum definition of Nat.IsPractical, written with Mathlib Finsets. -/
def practical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ m = ∑ i ∈ s, i

def qualifies (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ s : ℕ, n ≤ 2*s → s < n → practical s → practical (n-s)

def known : List ℕ := [2,3,4,5,6,8,10,12,14,16,18,20,24,36,48,60,72,84,96,120]

end PracticalComplements

/-! Subset sums and the practical component, adapted from the proof in
the contributor's reduction of Coleman's A017666 (open-math-agents PR 5541).
The prime-power argument is the Stewart–Sierpiński characterization. -/

namespace PracticalComplements
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def subsetSums (A : Set ℕ) : Set ℕ :=
  {m | ∃ s : Finset ℕ, (s : Set ℕ) ⊆ A ∧ m = ∑ i ∈ s, i}

def positivePractical (n : ℕ) : Prop := 0 < n ∧ practical n

theorem practical_one : practical 1 := by
  intro m hm
  interval_cases m
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩


lemma covered_digit_split {m a b p : ℕ} (hp : 0 < p) (hg : p ≤ a + 1)
    (hm : m ≤ a + p * b) : ∃ x ≤ a, ∃ y ≤ b, m = x + p * y := by
  by_cases h : m / p ≤ b
  · have hr := Nat.mod_lt m hp
    have he := Nat.div_add_mod m p
    exact ⟨m % p, by omega, m / p, h, by omega⟩
  · have hle := Nat.mul_le_mul_left p (show b ≤ m / p by omega)
    have he := Nat.mul_div_le m p
    exact ⟨m - p * b, by omega, b, le_rfl, by omega⟩

lemma covered_union_image (A B : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (hd : Disjoint A (B.image (p * ·))) (hg : p ≤ (∑ a ∈ A, a) + 1)
    (hA : ∀ x, x ≤ ∑ a ∈ A, a → x ∈ subsetSums (A : Set ℕ))
    (hB : ∀ x, x ≤ ∑ b ∈ B, b → x ∈ subsetSums (B : Set ℕ)) :
    ∀ m, m ≤ ∑ d ∈ A ∪ (B.image (p * ·)), d →
      m ∈ subsetSums ((A ∪ (B.image (p * ·)) : Finset ℕ) : Set ℕ) := by
  have hsum (s : Finset ℕ) : (∑ d ∈ s.image (p * ·), d) = p * ∑ i ∈ s, i := by
    rw [Finset.sum_image, Finset.mul_sum]
    intro u hu v hv he
    exact Nat.mul_left_cancel hp he
  intro m hm
  rw [Finset.sum_union hd, hsum] at hm
  obtain ⟨x, hx, y, hy, he⟩ := covered_digit_split hp hg hm
  obtain ⟨s, hs, es⟩ := hA x hx
  obtain ⟨t, ht, et⟩ := hB y hy
  have hs' : s ⊆ A := hs
  have ht' : t.image (p * ·) ⊆ B.image (p * ·) := Finset.image_subset_image ht
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · exact Finset.union_subset_union hs' ht'
  · rw [Finset.sum_union (hd.mono hs' ht'), hsum, ← es, ← et]
    exact he

lemma practical_prime_layer {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (e : ℕ) :
    (c * p ^ (e + 1)).divisors =
      c.divisors ∪ ((c * p ^ e).divisors.image (p * ·)) := by
  have hn : c * p ^ (e + 1) ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have hn' : c * p ^ e ≠ 0 := Nat.mul_ne_zero hc.ne' (pow_ne_zero _ hp.ne_zero)
  have he : c * p ^ (e + 1) = p * (c * p ^ e) := by rw [pow_succ]; ac_rfl
  ext d
  simp only [Finset.mem_union, Nat.mem_divisors, hn, hn', hc.ne', ne_eq,
    not_false_eq_true, and_true, Finset.mem_image]
  constructor
  · intro h
    by_cases hpd : p ∣ d
    · obtain ⟨u, rfl⟩ := hpd
      rw [he] at h
      exact Or.inr ⟨u, Nat.dvd_of_mul_dvd_mul_left hp.pos h, rfl⟩
    · exact Or.inl (((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _).dvd_of_dvd_mul_right h)
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact dvd_mul_of_dvd_left h _
    · rw [he]
      exact Nat.mul_dvd_mul_left p hu

lemma cover_mul_prime_pow {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (hcp : c.Coprime p)
    (hgap : p ≤ (∑ d ∈ c.divisors, d) + 1)
    (hcover : ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ))
    (e : ℕ) : ∀ m, m ≤ ∑ d ∈ (c * p ^ e).divisors, d →
      m ∈ subsetSums ((c * p ^ e).divisors : Set ℕ) := by
  induction e with
  | zero => simpa using hcover
  | succ e ih =>
    rw [practical_prime_layer hc hp e]
    apply covered_union_image _ _ hp.pos _ hgap hcover ih
    apply Finset.disjoint_left.mpr
    intro d hd hdp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hdp
    exact (hp.coprime_iff_not_dvd.mp hcp.symm)
      ((dvd_mul_right p t).trans (Nat.mem_divisors.mp hd).1)

theorem whole_le_sigma {c : ℕ} (hc : 0 < c) : c ≤ σ 1 c := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hc.ne'⟩)

theorem coprime_to_tail {c b t : ℕ} (ht : 0 < t) (hbound : t ≤ σ 1 c + 1)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ b → σ 1 c + 1 < p) : t.Coprime b := by
  by_contra h
  obtain ⟨p, hp, hpt, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge ((Nat.le_of_dvd ht hpt).trans hbound)) (hrough p hp hpb)

theorem practical_divisor_dvd_prefix {c b d : ℕ} (hc : 0 < c)
    (hd : positivePractical d) (hdiv : d ∣ c * b)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ b → σ 1 c + 1 < p) : d ∣ c := by
  have small (t : ℕ) (ht : 0 < t) (hsize : t ≤ σ 1 c + 1) (htd : t ∣ d) : t ∣ c :=
    (coprime_to_tail ht hsize hrough).dvd_of_dvd_mul_right (htd.trans hdiv)
  by_contra h
  have hsize : σ 1 c + 1 ≤ d := by
    by_contra! hdsmall
    exact h (small d hd.1 (by omega) dvd_rfl)
  obtain ⟨S, hS, hsum⟩ := hd.2 _ hsize
  have hsub : S ⊆ c.divisors := by
    intro x hx
    have hxdiv := Nat.mem_divisors.mp (hS hx)
    have hxle : x ≤ ∑ i ∈ S, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hx
    exact Nat.mem_divisors.mpr ⟨small x (Nat.pos_of_dvd_of_pos hxdiv.1 hd.1) (hsum ▸ hxle) hxdiv.1, hc.ne'⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun i : ℕ => i) (by intros; omega)
  rw [← ArithmeticFunction.sigma_one_apply] at hle
  omega

theorem component_from_cover
    {n : ℕ} (hn : 0 < n) (hnot : ¬ positivePractical n)
    (b c : ℕ) (hcb : n = c * b) (hcop : c.Coprime b)
    (hcover : ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ)) :
    ∃ u v : ℕ, n = u * v ∧ 1 < v ∧ u.Coprime v ∧
      ∀ p : ℕ, p.Prime → p ∣ v → σ 1 u + 1 < p := by
  induction b using Nat.strong_induction_on generalizing c with
  | h b ih =>
    have hc : 0 < c := by by_contra! hz; simp_all
    have hb : 0 < b := by by_contra! hz; simp_all
    have hb1 : b ≠ 1 := by
      rintro rfl
      simp only [mul_one] at hcb
      subst n
      apply hnot
      refine ⟨hc, fun m hm => hcover m (hm.trans ?_)⟩
      simpa only [ArithmeticFunction.sigma_one_apply] using whole_le_sigma hc
    by_cases hr : ∀ p : ℕ, p.Prime → p ∣ b → σ 1 c + 1 < p
    · exact ⟨c, b, hcb, by omega, hcop, hr⟩
    push Not at hr
    obtain ⟨p, hp, hpb, hl⟩ := hr
    obtain ⟨e, t, hpt, hbt⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' p hp.ne_one
    have he : e ≠ 0 := by rintro rfl; simp_all
    have ht : 0 < t := by by_contra! hz; simp_all
    have hpow : 1 < p ^ e := one_lt_pow₀ hp.one_lt he
    have htb : t < b := by rw [hbt]; simpa using Nat.mul_lt_mul_of_pos_right hpow ht
    have htt : t ∣ b := by rw [hbt]; exact dvd_mul_left _ _
    have hcp := Nat.Coprime.coprime_dvd_right hpb hcop
    have hct := Nat.Coprime.coprime_dvd_right htt hcop
    have hptcop := hp.coprime_iff_not_dvd.mpr hpt
    apply ih t htb (c * p ^ e)
    · rw [hcb, hbt, Nat.mul_assoc]
    · exact hct.mul_left (hptcop.pow_left e)
    · exact cover_mul_prime_pow hc hp hcp (by simpa only [ArithmeticFunction.sigma_one_apply] using hl) hcover e

theorem has_practical_component {n : ℕ} (hn : 0 < n) (hnot : ¬ positivePractical n) :
    ∃ u v : ℕ, n = u * v ∧ 1 < v ∧ u.Coprime v ∧
      ∀ p : ℕ, p.Prime → p ∣ v → σ 1 u + 1 < p := by
  apply component_from_cover hn hnot n 1 (by simp) (by simp)
  intro m hm
  apply practical_one m
  simpa using hm

end PracticalComplements

namespace PracticalComplements

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def fullCover (c : ℕ) : Prop :=
  ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ)

private theorem practical_of_cover {c : ℕ} (hc : 0 < c) (h : fullCover c) : practical c := by
  intro m hm
  exact h m (hm.trans (by simpa only [sigma_one_apply] using whole_le_sigma hc))

theorem practical_mul_small {m j : ℕ} (hm : practical m) (hm0 : 0 < m)
    (hj : 0 < j) (hjbound : j ≤ m) : practical (m*j) := by
  by_contra h
  obtain ⟨c,b,hcb,hbig,hcop,hrough⟩ := has_practical_component (Nat.mul_pos hm0 hj) (fun hh => h hh.2)
  have hc : 0 < c := by by_contra! hz; simp_all
  have hmc : m ∣ c := practical_divisor_dvd_prefix hc ⟨hm0,hm⟩
    (hcb ▸ dvd_mul_right m j) hrough
  have hjs : j ≤ σ 1 c+1 := by
    have := Nat.le_of_dvd hc hmc
    have := whole_le_sigma hc
    omega
  have hcop' : (m*j).Coprime b :=
    (Nat.Coprime.coprime_dvd_left hmc hcop).mul_left (coprime_to_tail hj hjs hrough)
  have hd : b ∣ m*j := hcb.symm ▸ dvd_mul_left b c
  have e := hcop'.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at e
  omega

private theorem cover_two_pow (b : ℕ) : fullCover (2^b) := by
  have h1 : fullCover 1 := by
    intro m hm
    exact practical_one m (by simpa using hm)
  simpa only [fullCover, one_mul] using cover_mul_prime_pow (c := 1) (by decide) Nat.prime_two
    (by simp) (by simp) h1 b

theorem sigma_two_pow (b : ℕ) : σ 1 (2^b)+1 = 2*(2^b) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa [pow_succ, Nat.mul_comm] using geom_sum_mul_add (1:ℕ) (b+1)

theorem practical_base (b a p : ℕ) (hp : p.Prime) (hsize : p ≤ 2*(2^b)) :
    practical (2^b*p^a) := by
  apply practical_of_cover (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hp.pos _))
  by_cases h : p = 2
  · subst p
    simpa only [← pow_add] using cover_two_pow (b+a)
  · have hcop : (2^b).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h) |>.pow_left b
    exact cover_mul_prime_pow (pow_pos (by decide) _) hp hcop
      (by rwa [← sigma_one_apply, sigma_two_pow]) (cover_two_pow b) a

theorem not_practical_rough {t b : ℕ} (ht : 2*(2^b) < t) (h2 : ¬2^(b+1)∣t)
    (hOdd : ∀ r, r.Prime → r≠2 → r≤2*(2^b) → ¬r∣t) : ¬practical t := by
  intro hp
  have ht0 : 0 < t := by omega
  obtain ⟨e,u,hu,heu⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0.ne' 2 (by decide)
  have heb : e ≤ b := by
    by_contra! h
    exact h2 ((pow_dvd_pow 2 h).trans (heu ▸ dvd_mul_right (2^e) u))
  have hpow : 2^e ≤ 2^b := Nat.pow_le_pow_right (by decide) heb
  have hs : ∀ r, r.Prime → r∣u → σ 1 (2^e)+1 < r := by
    intro r hr hd
    rw [sigma_two_pow]
    by_contra! h
    have hne : r ≠ 2 := fun he => hu (he ▸ hd)
    apply hOdd r hr hne (by omega)
    exact hd.trans (heu ▸ dvd_mul_left u (2^e))
  have hdiv : t ∣ 2^e := practical_divisor_dvd_prefix (pow_pos (by decide) _) ⟨ht0,hp⟩
    (dvd_of_eq heu) hs
  have := Nat.le_of_dvd (pow_pos (by decide) _) hdiv
  omega

end PracticalComplements

namespace PracticalPentagonal

open PracticalComplements ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The unrestricted practical multiplier used in both pentagonal constructions. -/
theorem practical_mul_sigma {m j : ℕ} (hm : practical m) (hm0 : 0 < m)
    (hj : 0 < j) (h : j ≤ σ 1 m + 1) : practical (m*j) := by
  by_contra hnot
  obtain ⟨c,b,hcb,_,hcop,hrough⟩ :=
    has_practical_component (Nat.mul_pos hm0 hj) (fun hh => hnot hh.2)
  have hc : 0 < c := by by_contra! hz; simp_all
  have hmc : m ∣ c := practical_divisor_dvd_prefix hc ⟨hm0,hm⟩
    (hcb ▸ dvd_mul_right m j) hrough
  have hsig : σ 1 m ≤ σ 1 c := by
    simp only [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Nat.divisors_subset_of_dvd hc.ne' hmc) (by intros; omega)
  have hcop' : (m*j).Coprime b :=
    (Nat.Coprime.coprime_dvd_left hmc hcop).mul_left (coprime_to_tail hj (by omega) hrough)
  have hd : b ∣ m*j := hcb.symm ▸ dvd_mul_left b c
  have e := hcop'.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at e
  omega

def eqn (n k : ℤ) : ℤ := 3*k^2-k-2*n

/-- Lift the pentagonal quadratic once, preserving the chosen class at the old modulus. -/
theorem lift_double {n k q : ℤ} (hq : 2 ∣ q) (h : q ∣ eqn n k) :
    ∃ k' : ℤ, q ∣ k'-k ∧ 2*q ∣ eqn n k' := by
  obtain ⟨v,hv⟩ := h
  by_cases he : 2 ∣ v
  · obtain ⟨t,ht⟩ := he
    exact ⟨k, by simp, ⟨t, by rw [hv, ht]; ring⟩⟩
  · obtain ⟨w,hw⟩ := hq
    have ht : v = 2*(v/2)+1 := by omega
    refine ⟨k+q, by simp, ⟨v/2+3*k+3*w, ?_⟩⟩
    calc
      eqn n (k+q) = eqn n k + q*(6*k+3*q-1) := by unfold eqn; ring
      _ = (2*q)*(v/2+3*k+3*w) := by rw [hv]; linear_combination q*ht + 3*q*hw

/-- A finite seed root yields a root at every dyadic scaling, in the same seed class. -/
theorem lift_dyadic {n k q : ℤ} (hq : 2 ∣ q) (h : q ∣ eqn n k) (e : ℕ) :
    ∃ k' : ℤ, q ∣ k'-k ∧ q*2^e ∣ eqn n k' := by
  induction e with
  | zero => exact ⟨k, by simp, by simpa using h⟩
  | succ e ih =>
    obtain ⟨x,hx,hr⟩ := ih
    obtain ⟨y,hy,hr'⟩ := lift_double (dvd_mul_of_dvd_left hq _) hr
    refine ⟨y, ?_, ?_⟩
    · have hxy : q ∣ y-x := (dvd_mul_right q (2^e)).trans hy
      simpa using dvd_add hxy hx
    · convert hr' using 1 <;> ring

end PracticalPentagonal

namespace SunPentagonal

open PracticalComplements PracticalPentagonal ArithmeticFunction
open scoped ArithmeticFunction.sigma

def pent (k : ℤ) : ℤ := k * (3*k-1) / 2

def Represented (n : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ practical t ∧ ∃ k : ℤ, (n : ℤ) = t + pent k

def Roots (m : ℕ) : Prop := ∀ n : ℕ, ∃ k : ℤ, 2*(m : ℤ) ∣ eqn n k

private theorem sigma_double {m : ℕ} (hm : 0 < m) : 2*(σ 1 m)+1 ≤ σ 1 (2*m) := by
  simp only [sigma_one_apply]
  let ds := m.divisors.image (2*·)
  have hsub : insert 1 ds ⊆ (2*m).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by positivity⟩
  have hnot : 1 ∉ ds := by
    intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
    omega
  have hsum : (∑ d ∈ ds, d) = 2*∑ d ∈ m.divisors, d := by
    unfold ds
    rw [Finset.sum_image, Finset.mul_sum]
    intro u _ v _ he
    exact Nat.mul_left_cancel (by decide : 0 < 2) he
  calc
    _ = ∑ d ∈ insert 1 ds, d := by rw [Finset.sum_insert hnot, hsum]; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)

private theorem finite_roots {m : ℕ} (hm : 0 < m)
    (h : ∀ i : Fin m, ∃ j : Fin (2*m), 2*(m:ℤ) ∣ eqn i.val j.val) : Roots m := by
  intro n
  obtain ⟨j,t,ht⟩ := h ⟨n % m, Nat.mod_lt n hm⟩
  have hsplit : (n:ℤ) = (n % m : ℕ) + (m:ℤ)*(n / m : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n m).symm
  refine ⟨j.val,t-(n / m : ℕ),?_⟩
  change eqn (n % m : ℕ) (j.val : ℤ) = _ at ht
  unfold eqn at ht ⊢
  linear_combination ht - 2*hsplit

private theorem roots_double {m : ℕ} (h : Roots m) : Roots (2*m) := by
  intro n
  obtain ⟨k,hk⟩ := h n
  obtain ⟨x,_,hr⟩ := lift_double (dvd_mul_right 2 (m:ℤ)) hk
  exact ⟨x, by simpa using hr⟩

private theorem pent_twice (k : ℤ) : 2*pent k = k*(3*k-1) := by
  have h : 2 ∣ k*(3*k-1) := by
    have h0 := Int.emod_nonneg k (by decide : (2:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 2)
    by_cases he : k%2 = 0
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero he) _
    · apply dvd_mul_of_dvd_right
      exact ⟨3*(k/2)+1,by omega⟩
  exact Int.mul_ediv_cancel' h

private theorem centered {m n : ℕ} (hm : 0 < m) (hr : Roots m) :
    ∃ k : ℤ, -(m:ℤ) ≤ k ∧ k ≤ m ∧ (m:ℤ) ∣ (n:ℤ)-pent k := by
  obtain ⟨j,t,ht⟩ := hr n
  let M := (m:ℤ)
  let q := (j+M)/(2*M)
  let k := (j+M)%(2*M)-M
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hm
  have he : j = k+2*M*q := by
    have := Int.emod_add_mul_ediv (j+M) (2*M)
    dsimp [k,q]; linarith
  have h0 := Int.emod_nonneg (j+M) (by positivity : 2*M ≠ 0)
  have h1 := Int.emod_lt_of_pos (j+M) (by positivity : 0 < 2*M)
  refine ⟨k,by dsimp [k]; linarith,by dsimp [k]; linarith, ?_⟩
  change eqn n j = 2*M*t at ht
  refine ⟨q*(6*k+6*M*q-1)-t, ?_⟩
  unfold eqn at ht
  rw [he] at ht
  change (n:ℤ)-pent k = M*_
  have hp2 := pent_twice k
  clear_value k q M
  nlinarith only [ht,hp2]

private theorem pent_nonneg (k : ℤ) : 0 ≤ pent k := by
  have hp := pent_twice k
  by_cases h : 0 < k
  · nlinarith [mul_nonneg (by omega : 0≤k) (by omega : 0≤3*k-1)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : k≤0) (by omega : 3*k-1≤0)]

def Row (n : ℕ) : Prop := ∃ m : ℕ, 3 ≤ m ∧ practical m ∧ Roots m ∧
  3*m^2+m < 2*n ∧ n ≤ m*(σ 1 m+1)

theorem row_represents {n : ℕ} (h : Row n) : Represented n := by
  obtain ⟨m,hm,hp,hr,hl,hu⟩ := h
  obtain ⟨k,h0,h1,t,ht⟩ := centered (n := n) (by omega : 0 < m) hr
  have hp2 := pent_twice k
  have hk2 : k^2 ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0≤(m:ℤ)-k) (by omega : 0≤(m:ℤ)+k)]
  have hli : 3*(m:ℤ)^2+m < 2*(n:ℤ) := by exact_mod_cast hl
  have hn : pent k < n := by nlinarith
  have hti : 0 < t := by
    by_contra! hn'
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(m:ℤ)) hn'
    omega
  have hbound : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have hmul : (m:ℤ)*t ≤ n := by have := pent_nonneg k; omega
  have hnat : m*t.toNat ≤ n := by
    rw [← hbound] at hmul
    exact_mod_cast hmul
  have htbound : t.toNat ≤ σ 1 m+1 := Nat.le_of_mul_le_mul_left (hnat.trans hu) (by omega)
  refine ⟨m*t.toNat, Nat.mul_pos (by omega) (by omega),
    practical_mul_sigma hp (by omega) (by omega) htbound,k,?_⟩
  push_cast
  rw [hbound]
  omega

private theorem row_double {t n : ℕ} (h : Row t) (hl : 4*t ≤ n+3) (hu : n ≤ 4*t) :
    Row n := by
  obtain ⟨m,hm,hp,hr,hlo,hhi⟩ := h
  have hsig := sigma_double (by omega : 0 < m)
  have hsigpos := whole_le_sigma (by omega : 0 < m)
  refine ⟨2*m,by omega, by simpa [Nat.mul_comm] using
    (practical_mul_sigma hp (by omega) (by omega : 0 < 2) (by omega)),roots_double hr,?_,?_⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left (2*m) hsig]

set_option maxRecDepth 8192 in
private theorem base_roots {m : ℕ} (h : m=48 ∨ m=54 ∨ m=64 ∨ m=72) : Roots m := by
  rcases h with rfl|rfl|rfl|rfl <;> apply finite_roots (by decide) <;> decide +kernel

private theorem base_rows {n : ℕ} (hn : 3481 ≤ n) (hn' : n ≤ 13924) : Row n := by
  by_cases h1 : n ≤ 6000
  · refine ⟨48,by decide,?_,base_roots (Or.inl rfl),by omega,?_⟩
    · exact practical_base 4 1 3 (by decide) (by decide)
    · change n ≤ 6000; omega
  by_cases h2 : n ≤ 6534
  · refine ⟨54,by decide,?_,base_roots (Or.inr (Or.inl rfl)),by omega,?_⟩
    · exact practical_base 1 3 3 (by decide) (by decide)
    · change n ≤ 6534; omega
  by_cases h3 : n ≤ 8192
  · refine ⟨64,by decide,?_,base_roots (Or.inr (Or.inr (Or.inl rfl))),by omega,?_⟩
    · exact practical_base 6 0 2 (by decide) (by decide)
    · change n ≤ 8192; omega
  · refine ⟨72,by decide,?_,base_roots (Or.inr (Or.inr (Or.inr rfl))),by omega,?_⟩
    · exact practical_base 3 2 3 (by decide) (by decide)
    · change n ≤ 14112; omega

theorem row_of_large (n : ℕ) (hn : 3481 ≤ n) : Row n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 13924
    · exact base_rows hn h
    · exact row_double (ih ((n+3)/4) (by omega) (by omega)) (by omega) (by omega)

end SunPentagonal

namespace SunPentagonal

/-- Each 18-bit record stores the dyadic exponent, multiplier and signed index. -/
def packed : ℕ → ℕ
  | 0 => 0x6420d80736c14da0736a18db862621cd9873641cd80636c209a0636a14db8426218d98636418d80536c189a0536a20978726214d98536414d80826c109a0826a1898072622099882642098062621c99872641c98052621899862641898042621499852641498032621099842641098041620c99832640c9a031621059841641059831640c59821640859820640819010
  | 1 => 0x6440d80f36c34da0f36a38db8b3623cd98f3643cd80e36c30da0e36a34db8a36238d98e36438d80d36c2cda0d36a30db8936234d98d36434d80c36c28da0c36a2cdb8836230d98c36430d80b36c24da0b36a28db873622cd98b3642cd80a36c20da0a36a24db8636228d98a36428d80936c1cda0936a20db8536224d98936424d80836c18da0836a1cdb8826220d9883
  | 2 => 0x6431178b4723cd58e36a2d140825c29161035a25180b46c291a0b4742cdb894622d198b4642d178a47234d58c36a291c0f35c25160e35a40d80a46c251a0a47424db9036229198a4642917894722cd58a36a251b8f35c40d60c35a38d80946c40da094741cdb8e36225198946425179036c3cd58836a40db8d35c38d60a35a30d81036c38da1036a3cdb8c36240d9903
  | 3 => 0x6441178f45240d58b46a3d140c35c39160c45a35180f46c391a0f454251b8d4623d198f4643d178e45238d58a46a39140a35c35160b45a31180e46c351a0e45440db8c46239198e46439178d45230d58946a35140835c31160a45a2d180d46c311a0d4743cdb8b46235198d46435178c45228d59036a31140635c2d160945a29180c46c2d1a0c47434db8a46231198c4
  | 4 => 0x6451179345231158f46a4d140a45c49161045a45181346c491a13454351b914624d19934644d17924522d158e46a49140945c45160f45a41181246c451a12454311b9046249199246449179145229158d46a45141035c41160e45a3d181146c411a114542d1b8f46245199146445179045225158c46a41140e35c3d160d45a39181046c3d1a10454291b8e4624119904
  | 5 => 0x6461179745241159346a5d140e45c59161445a55181746c591a17454451b954625d19974645d17964523d159246a59140d45c55161345a51181646c551a16454411b9446259199646459179545239159146a55140c45c51161245a4d181546c511a154543d1b9346255199546455179445235159046a51140b45c4d161145a49181446c4d1a14454391b924625119944
  | 6 => 0x6471179b45251159746a6d141245c69161845a65181b46c691a1b454551b994626d199b4646d179a4524d159646a69141145c65161745a61181a46c651a1a454511b9846269199a46469179945249159546a65141045c61161645a5d181946c611a194544d1b9746265199946465179845245159446a61140f45c5d161545a59181846c5d1a18454491b964626119984
  | 7 => 0x6481179f45261159b46a7d141645c79161c45a75181f46c791a1f454651b9d4627d199f4647d179e4525d159a46a79141545c75161b45a71181e46c751a1e454611b9c46279199e46479179d45259159946a75141445c71161a45a6d181d46c711a1d4545d1b9b46275199d46475179c45255159846a71141345c6d161945a69181c46c6d1a1c454591b9a46271199c4
  | 8 => 0x6449601245271159f47479141a45c455620484311f9446c455d9c454751c2047c591e1a47a6117915526d159e46a45541948239161f45a811811572791a11554711ba046245599156445601045269159d47471141845c81161e45a7d1f9246c811d9a4546d1b9f47c511e1847a5917a045265159c46a81141745c7d161d45a79182046c7d1a20454691b9e4628119a04
  | 9 => 0x6451601645281121547445541e45c4d5612584411f9846c4d5da044a5d1c1257c691e1e47a7117935527d159156a4d541d48249119145a495813572455a13554811b925624d59935644d601445279121347481141c45c495611584391f9646c495d9e4547d1c1157c611e1c47a6917925527515a046a49541b48241118f45a455812572811a12554791b915624959925
  | 10 => 0x6459601a4524952194744d541155c555614584511f9c46c555d9254a6d1c1457c791e1157a81179554c75159356a55539f48259119545a5158155724d5a15554495b9456255599556455601845245521747449542045c515613584491f9a46c515d9154a651c1357c711e2047a79179454c6d159256a51541f48251119345a4d5814572495a14554455b935625159945
  | 11 => 0x6461601e45251521d47455541355c5d5616584611fa046c5d5d9454a7d1c1657c455e1357a49579758c29159556a5d638c38269119945a595817572555a17554515b965625d59975645d601c4524d521b47451541255c595615584591f9e46c595d9354a751c1557c811e1257a45579654c7d159456a59638838261119745a555816572515a165544d5b955625959965
  | 12 => 0x646960115525962164745d541555c655618584711f9256c655d9658a491c1857c4d5e1557a51579958c39159756a65638a48279119d45a6158195725d5a19554595b9856265599956465602045255521f47459541455c615617584691f9156c615d9558a411c1757c495e1457a4d579858c31159656a61639038271119b45a5d5818572595a18554555b975626159985
  | 13 => 0x6471601355261621a47465541755c6d561a584811f9456c6d5d9858a591c1a57c555e1757a59579b58c49159956a6d638e48245619c45a69581b572655a1b554615b9a5626d599b5646d60125525d621847461541655c695619584791f9356c695d9758a511c1957c515e1657a55579a58c41159856a69638c48281119f45a65581a572615a1a5545d5b9956269599a5
  | 14 => 0x6479601555269621e4746d541955c75561c584495f9656c755d9a58a691c1c57c5d5e1957a61579d58c59159b56a7563924824d61a045a71581d5726d5a1d554695b9c56275599d56475601455265621c47469541855c71561b584455f9556c715d9958a611c1b57c595e1857a5d579c58c51159a56a71639048249619e45a6d581c572695a1c554655b9b56271599c5
  | 15 => 0x6481601755271621157475541b55c7d561e584515f9856c7d5d9c58a791c1e57c655e1b57a69579f58c69159d56a7d639648255619255a79581f572755a1f554715b9e5627d599f5647d60165526d622047471541a55c79561d5844d5f9756c795d9b58a711c1d57c615e1a57a65579e58c61159c56a79639448251619155a75581e572715a1e5546d5b9d56279599e5
  | 16 => 0x648960195527962135747d541d55c855620584595f9a56c855d9e58a455c2057c6d5e1d57a7157a158c79159f56a85639a4825d619455a8158215727d5a21554795ba05628559a156485601855275621257479541c55c81561f584555f9956c815d9d58a811c1f57c695e1c57a6d57a058c71159e56a81639848259619355a7d5820572795a20554755b9f5628159a05
  | 17 => 0x6491601b55281621557485541f55c8d5622584615f9c56c8d5da058a4d5c2257c755e1f57a7957a358c4555a156a8d639e48265619655a895823572855a23554815ba25628d59a35648d601a5527d621457481541e55c8956215845d5f9b56c895d9f58a495c2157c715e1e57a7557a258c8115a056a89639c48261619555a855822572815a225547d5ba15628959a25
  | 18 => 0x6499601d5528962175748d542155c955624584695f9e56c955da258a555c2457c7d5e2157a8157a558c4d55a356a9563915826d619855a9158255728d5a25554895ba45629559a556495601c55285621657489542055c915623584655f9d56c915da158a515c2357c795e2057a7d57a458c4955a256a9163a048269619755a8d5824572895a24554855ba35629159a45
  | 19 => 0x64a1601f55291621957495542355c9d5626584715fa056c9d5da458a5d5c2657c855e2357a8957a758c5555a556a9d639358275619a55a995827572955a27554915ba65629d59a75649d601e5528d621857491542255c9956255846d5f9f56c995da358a595c2557c815e2257a8557a658c5155a456a99639258271619955a955826572915a265548d5ba55629959a65
  | 20 => 0x64a9602155299621b5749d542555ca55628584795fa256ca55da658a655c2857c8d5e2557a9157a958c5d55a756aa563955827d619c55aa158295729d5a29554995ba8562a559a9564a5602055295621a57499542455ca15627584755fa156ca15da558a615c2757c895e2457a8d57a858c5955a656aa1639458279619b55a9d5828572995a28554955ba7562a159a85
  | 21 => 0x64b16023552a1621d574a5542755cad562a584815fa456cad5da858a6d5c2a57c955e2757a9957ab58c6555a956aad639758285619e55aa9582b572a55a2b554a15baa562ad59ab564ad60225529d621c574a1542655ca956295847d5fa356ca95da758a695c2957c915e2657a9557aa58c6155a856aa9639658281619d55aa5582a572a15a2a5549d5ba9562a959aa5
  | 22 => 0x64b96025552a9621f574ad542955cb5562c584895fa656cb55daa58a755c2c57c9d5e2957aa157ad58c6d55ab56ab563995828d61a055ab1582d572ad5a2d554a95bac562b559ad564b56024552a5621e574a9542855cb1562b584855fa556cb15da958a715c2b57c995e2857a9d57ac58c6955aa56ab1639858289619f55aad582c572a95a2c554a55bab562b159ac5
  | 23 => 0x64c16027552b16221574b5542b55cbd562e584915fa856cbd5dac58a7d5c2e57ca55e2b57aa957af58c7555ad56abd639b5829561a255ab9582f572b55a2f554b15bae562bd59af564bd6026552ad6220574b1542a55cb9562d5848d5fa756cb95dab58a795c2d57ca15e2a57aa557ae58c7155ac56ab9639a5829161a155ab5582e572b15a2e554ad5bad562b959ae5
  | 24 => 0x64c96029552b96223574bd542d55cc55630584995faa56cc55dae58a855c3057cad5e2d57ab157b158c7d55af56ac5639d5829d61a455ac15831572bd5a31554b95bb0562c559b1564c56028552b56222574b9542c55cc1562f584955fa956cc15dad58a815c2f57ca95e2c57aad57b058c7955ae56ac1639c5829961a355abd5830572b95a30554b55baf562c159b05
  | 25 => 0x64d1602b552c16225574c5542f55ccd5632584a15fac56ccd5db058a8d5c3257cb55e2f57ab957b358c8555b156acd639f582a561a655ac95833572c55a33554c15bb2562cd59b3564cd602a552bd6224574c1542e55cc956315849d5fab56cc95daf58a895c3157cb15e2e57ab557b258c8155b056ac9639e582a161a555ac55832572c15a32554bd5bb1562c959b25
  | 26 => 0x64d9602d552c96227574cd543155cd55634584a95fae56cd55db258a955c3457cbd5e3157ac157b558c8d55b356ad563a1582ad61a855ad15835572cd5a35554c95bb4562d559b5564d5602c552c56226574c9543055cd15633584a55fad56cd15db158a915c3357cb95e3057abd57b458c8955b256ad163a0582a961a755acd5834572c95a34554c55bb3562d159b45
  | 27 => 0x64e1602f552d16229574d5543355cdd5636584b15fb056cdd5db458a9d5c3657cc55e3357ac957b758c9555b556add63a3582b561aa55ad95837572d55a37554d15bb6562dd59b7564dd602e552cd6228574d1543255cd95635584ad5faf56cd95db358a995c3557cc15e3257ac557b658c9155b456ad963a2582b161a955ad55836572d15a36554cd5bb5562d959b65
  | 28 => 0x64e96031552d9622b574dd543555ce55638584b95fb256ce55db658aa55c3857ccd5e3557ad157b958c9d55b756ae563a5582bd61ac55ae15839572dd5a39554d95bb8562e559b9564e56030552d5622a574d9543455ce15637584b55fb156ce15db558aa15c3757cc95e3457acd57b858c9955b656ae163a4582b961ab55add5838572d95a38554d55bb7562e159b85
  | 29 => 0x64f16033552e1622d574e5543755ced563a584c15fb456ced5db858aad5c3a57cd55e3757ad957bb58ca555b956aed63a7582c561ae55ae9583b572e55a3b554e15bba562ed59bb564ed6032552dd622c574e1543655ce95639584bd5fb356ce95db758aa95c3957cd15e3657ad557ba58ca155b856ae963a6582c161ad55ae5583a572e15a3a554dd5bb9562e959ba5
  | 30 => 0x64f96035552e9622f574ed543955cf5563c584c95fb656cf55dba58ab55c3c57cdd5e3957ae157bd58cad55bb56af563a9582cd61b055af1583d572ed5a3d554e95bbc562f559bd564f56034552e5622e574e9543855cf1563b584c55fb556cf15db958ab15c3b57cd95e3857add57bc58ca955ba56af163a8582c961af55aed583c572e95a3c554e55bbb562f159bc5
  | 31 => 0x65016037552f16231574f5543b55cfd563e584d15fb856cfd5dbc58abd5c3e57ce55e3b57ae957bf58cb555bd56afd63ab582d561b255af9583f572f55a3f554f15bbe562fd59bf564fd6036552ed6230574f1543a55cf9563d584cd5fb756cf95dbb58ab95c3d57ce15e3a57ae557be58cb155bc56af963aa582d161b155af5583e572f15a3e554ed5bbd562f959be5
  | 32 => 0x6485a039552f96233574fd543d542d15640584d95fba532915dbe58ac55c4057ced5e3d57af1503258cbd55bf5349963ad582dd61b455b014fb0572fd4da8554f95bc053cb94e2a53ab16038552f56232574f9543c55d01563f584d55fb956d015dbd58ac15c3f57ce95e3c57aed57c058cb955be56b0163ac582d961b355afd5840572f95a40554f55bbf5630159c05
  | 33 => 0x6489a03b55301623552a71543f542d95621684e15fbc532995dc058acd5c2167cf55e3f57af9503458cc5523a534a163af582e561b655a858fb252c794daa555015ba163cc14e2c53ab9603a552fd623457501543e55c8591b8584dd5fbb56c859dbf58ac94ba057cf15e3e57af557a168cc155c056a85a3ae582e161b5544d95821673015a21654fd4c225628599a16
  | 34 => 0x648da03d55285a23752a7953c0542e15622684e95fbe532a15da168ad55c2267cfd499857b01503658ccd523c534a963b1582ed61b855a898fb452c814dac554859ba263cc94e2e53ac1603c54cf9623657485944055c8991ba584e55fbd56c898a1a58ad14ba257cf95e4057afd57a268cc955a166a89a3b0582e961b7544e15822672859a2264af14c245628999a26
  | 35 => 0x6491a03f55289a23952a8153a1642e95623684f15fc0532a95da268add5c236a26d499a57a85903858cd5523e534b163b3582f561ba55a8d8fb652c894dae554899ba363cd14e3053ac9603e54d01623857489942165c8d91bc584ed5fbf56c8d8a1c58ad94ba457d015e216a45d57a368cd155a266a8da3b2582f161b9544e95823672899a2364af94c265628d99a36
  | 36 => 0x6495a7a35528da23b52a8953a2642f15624684f95fa1632b15da368ae55c246a275499c57a89903a58cdd5240534b963b5582fd61bc55a918fb852c914db05548d9ba463cd94e3253ad1604054c85a23a5748d942265c9191be584f5681f56c918a1e58ae14ba657c859e226a46557a468cd955a366a91a3b4582f961bb544f158246728d9a2464b014c285629199a46
  | 37 => 0x6499a7a555291a23d52a9153a3642f95625685015fa2632b95da468aed5c256a27d499e57a8d903c58ce55221634c163b759c9d61be55a958fba52c994db2554919ba563ce14e3453ad9602164c89a23c57491942365c9591c0584fd682156c958a2058ae94ba857c899e236a46d57a568ce155a466a95a3b65830161bd544f95825672919a2564a858c2a5629599a56
  | 38 => 0x649da7a755295a23f52a9953a4643015626684859fa3632c15da568af55c266a28549a057a91903e58ced5222634c963b959ca561c055a998fbc52ca14db4554959ba663ce94e3653ae1602264c8da23e57495942465c9991a169aad682356c998a2258af14baa57c8d9e246a47557a668ce955a566a99a3b858285a1bf545015826672959a2664a898c2c5629999a66
  | 39 => 0x64a1a7a955299a5b352aa153a5642859627684899fa4632c95da668afd5c276a28d49a257a95904058cf55223634d163bb59cad61a165a9d8fbe52ca94db6554999ba763cf14e3853ae9602364c91a24057499942565c9d91a269ab5682556c9d8a2458af94bac57c919e256a47d57a768cf155a666a9da3ba58289a62f544859827672999a2764a8d8c2e5629d99a76
  | 40 => 0x64a5a7ab5529da5b552aa953a66428996286848d9fa5632d15da7694dd5c286a29549a457a99902168cfd5224634d963bd59cb561a265aa18fc052cb14db85549d9ba863cf94e3a53af1602464c95a2216749d942665ca191a369abd682756ca18a2658b014bae57c959e266a48557a868cf955a766aa1a3bc5828da6315448998286729d9a2864a918c30562a199a86
  | 41 => 0x64a9a7ad552a1a5b752ab153a76428d9629684919fa6632d95da8694e55c296a29d49a657a9d9022692ed5225634e163bf59cbd61a365aa58fa162cb94dba554a19ba963d014e3c53af9602564c99a222674a1942765ca591a469ac5682956ca58a2858a858bb057c999e276a48d57a968d0155a866aa5a3be58291a6335448d9829672a19a2964a958c32562a599a96
  | 42 => 0x64ada7af552a5a5b952ab953a864291962a684959fa7632e15da9694ed5c2a6a2a549a857aa19023692f55226634e9643f59cc561a465aa98fa262cc14dbc554a59baa63c858e3e53b01602664c9da223674a5942865ca991a569acd682b56ca98a2a58a898bb257c9d9e286a49557aa68c8595a966aa9a3c058295a63554491982a672a59a2a64a998c34562a999aa6
  | 43 => 0x64b1a7b1552a9a5bb52ac153a964295962b684999fa8632e95daa694f55c2b6a2ad49aa57aa59024692fd5227634f1441039ccd61a565aad8fa362cc94dbe554a99bab63c898e4053a85a02764ca1a224674a9942965cad91a669ad5682d56cad8a2c58a8d8bb457ca19e296a49d57ab68c8995aa66aada3a168299a63754495982b672a99a2b64a9d8c36562ad99ab6
  | 44 => 0x64b5a7b3552ada5bd52ac953aa64299962c6849d9fa9632f15dab694fd5c2c6a2b549ac57aa99025612511228634f9440c49cd561a665ab18fa462cd14dc0554ad9bac63c8d8e2163a89a02864ca5a225674ad942a65cb191a769add682f56cb18a2e58a918bb657ca59e2a6a4a557ac68c8d95ab66ab1a3a26829da63954499982c672ad9a2c64aa18c38562b199ac6
  | 45 => 0x64b9a7b5552b1a5bf52ad153ab6429d962d684a19faa632f95dac614811c2d6a2bd49ae57aad902661261122963501441049cdd61a765ab58fa562cd94da1654b19bad63c918e2263a8da02964ca9a226674b1942b65cb591a869ae5683156cb58a3058a958bb857ca99e2b6a4ad57ad68c9195ac66ab5a3a3682a1a63b5449d982d672b19a2d64aa58c3a562b599ad6
  | 46 => 0x64bda7b7552b5859652ad953ac642a1962e684a59fab633015dad614495c2e6a2c549b057ab1902761271122a63485841449ce561a865ab98fa662ce14da2654b59bae63c958e2363a91a02a64cada227674b5942c65cb991a969aed683356cb98a3258a998bba57cad9e2c6a4b557ae68c9595ad66ab9a3a4682a5a63d544a1982e672b59a2e64aa98c3c562b999ae6
  | 47 => 0x64c1a7b9552b9859852ae153ad642a5962f684a99fac632859dae614515c2f6a2cd49b257ab5902861281122b63489841849ced61a965abd8fa762ce94da3654b99baf63c998e2463a95a02b64cb1a228674b9942d65cbd91aa69af5683556cbd8a3458a9d8bbc57cb19e2d6a4bd57af68c9995ae66abda3a5682a9a63f544a5982f672b99a2f64aad8c3e562bd99af6
  | 48 => 0x64c5a7bb552bd859a52ae953ae642a99630684ad9fad632899daf614595c306a2d549b457ab9902961249522c6348d841c49cf561aa65ac18fa862cf14da4654bd9bb063c9d8e2563a99a02c64cb5a229674bd942e65cc191ab69afd683756cc18a3658aa18bbe57cb59e2e6a4c557b068c9d95af66ac1a3a6682ad861c544a99830672bd9a3064ab18c40562c199b06
  | 49 => 0x64c9a7bd552c1859c52af153af642ad9631684b19fae6328d9db0614615c316a2dd49b657abd902a61251522d63491842049cfd61ab65ac58fa962cf94da5654c19bb163ca18e2663a9da02d64cb9a22a674c1942f65cc591ac61a89683956cc58a3858aa58bc057cb99e2f6a4cd57b168ca195b066ac5a3a7682b1861e544ad9831672c19a3164ab58c21662c599b16
  | 50 => 0x64cda7bf552c5859e52af953b0642b19632684b59faf632919db1614695c326a2e549b857ac1902b61259522e63495841251ca161ac65ac98faa62d014da6654c59bb263ca58e2763aa1a02e64cbda22b674c5943065cc991ad61a91683b56cc98a3a58aa98ba167cbd9e306a4d557b268ca595b166ac9a3a8682b58620544b19832672c59a3264ab98c22662c999b26
  | 51 => 0x64d187ae552c985a052b0153b1642b59633684b99fb0632959db2614715c336a2ed49ba57ac5902c61261522f63499841451ca961ad65acd8fab62c858da7654c99bb363ca98e2863aa5a02f64cc1a22c674c9943165ccd91ae61a99683d56ccd8a3c58aad8ba267cc19e316a4dd57b368ca995b266acda3a9682b98622544b59833672c99a3364abd8c23662cd99b36
  | 52 => 0x64d587b0552cd85a252a8593b2642b99634684bd9fb1632999db3614795c346a2f549bc57ac9902d6126952306349d841651cb161ae65ad18fac62c898da8654cd9bb463cad8e2963aa9a03064cc5a22d674cd943265cd191af61aa1683f56cd18a3e58ab18ba367cc59e326a4e557b468cad95b366ad1a3aa682bd8624544b99834672cd9a3464ac18c24662d199b46
  | 53 => 0x64d987b2552d185a452a8993b3642bd9635684c19fb26329d9db4614815c356a2fd49be57acd902e612715231634a1841851cb961af65ad58fad62c8d8da9654d19bb563cb18e2a63aada03164cc9a22e674d1943365cd591b061aa9483456cd58a4058ab58ba467cc99e336a4ed57b568cb195b466ad5a3ab682c18626544bd9835672d19a3564ac58c25662d599b56
  | 54 => 0x1ab1483656cd98a2168ab98ba567ccd9e346a4f557b668cb595b566ad9a3ac682c58628544c19836672d59a3664ac98c26662d999b66
  | _ => 0

end SunPentagonal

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
