import OMAReductions.R_oeis_a336431_R1_H1_R1

namespace HeptagonalAnnulus

/-- Divisor sum of an integer supported on 2 and 5. -/
def smoothSigma (e f : ℕ) : ℕ := (2^(e+1)-1)*((5^(f+1)-1)/4)

/-- The normalized phase lies in a valid signed interval, translated by a multiple of 2q. -/
def TailArc (lo hi A F : ℕ) (x : ℝ) : Prop :=
  ∃ (e f r : ℕ) (j : ℤ), 2≤e ∧ e≤A ∧ f≤F ∧
    5*hi^2+3*r ≤ 5*r^2+2*(2^e*5^f)*(smoothSigma e f+1) ∧
    (r:ℝ) ≤ |x-2*((2^e*5^f:ℕ):ℝ)*(j:ℝ)| ∧
    |x-2*((2^e*5^f:ℕ):ℝ)*(j:ℝ)| ≤ ((lo-1:ℕ):ℝ)

/-- The finite seed band covers all real phases of its common period. -/
def TailBand (lo hi A F : ℕ) : Prop :=
  ∀ x : ℝ, 0≤x → x≤2*((2^A*5^F:ℕ):ℝ) → TailArc lo hi A F x

end HeptagonalAnnulus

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

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

def G (k : ℤ) : ℤ := k*(5*k-3)/2

def residual (n : ℕ) (k : ℤ) : ℤ := 2*(n:ℤ)-k*(5*k-3)

def witness (n : ℕ) (k : ℤ) : Prop :=
  ∃ t : ℕ, 0<t ∧ practical t ∧ (n:ℤ)=(t:ℤ)+G k

private theorem sigma_scale {u v : ℕ} (hu : 0<u) (hv : 0<v) :
    v*σ 1 u ≤ σ 1 (v*u) := by
  let ds := u.divisors.image (v*·)
  have sub : ds ⊆ (v*u).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left v (Nat.dvd_of_mem_divisors hd), Nat.mul_pos hv hu |>.ne'⟩
  have he : ∑ y ∈ ds,y = v * ∑ x ∈ u.divisors,x := by
    rw [Finset.mul_sum]
    apply Finset.sum_image
    intro i _ j _ h
    exact Nat.mul_left_cancel hv h
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y : ℕ => y) sub (by intros; omega)
  simpa only [sigma_one_apply,he] using hs

private theorem ratio_scale {d n : ℕ} (hd : 0<d) (hn : 0<n) (dvd : d∣n)
    (base : 499*d ≤ 200*σ 1 d) : 499*n ≤ 200*σ 1 n := by
  obtain ⟨z,rfl⟩ := dvd
  have hz0 : 0<z := Nat.pos_of_mul_pos_left hn
  have hs := sigma_scale hd hz0
  rw [Nat.mul_comm z d] at hs
  calc
    499*(d*z) = z*(499*d) := by ring
    _ ≤ z*(200*σ 1 d) := Nat.mul_le_mul_left z base
    _ = 200*(z*σ 1 d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

private theorem base_factorization (a b : ℕ) :
    σ 1 (2^a*5^b) = (∑ i ∈ Finset.range (a+1),2^i)*(∑ i ∈ Finset.range (b+1),5^i) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Coprime 2 5).pow_left a).pow_right b),
    sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_five]

private theorem seed_ratio : 499*(2^9*5^4) ≤ 200*σ 1 (2^9*5^4) := by
  rw [base_factorization]
  decide

private theorem smooth {a b : ℕ} (ha : 9 ≤ a) (hb : 4 ≤ b) :
    practical (2^a*5^b) ∧ 499*(2^a*5^b) ≤ 200 * σ 1 (2^a*5^b) := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  refine ⟨practical_base a b 5 (by decide) (by omega),?_⟩
  exact ratio_scale (by decide) (by positivity)
    (Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 5 hb)) seed_ratio

private theorem lower_sq {x A : ℤ} (hA : 0≤A) (h : 10*x ≤ -A ∨ A ≤ 10*x) :
    A^2 ≤ 100*x^2 := by
  rcases h with h|h
  · nlinarith only [mul_nonneg (by omega : 0≤ -10*x-A) (by omega : 0≤ -10*x+A)]
  · nlinarith only [mul_nonneg (by omega : 0≤ 10*x-A) (by omega : 0≤10*x+A)]

private theorem numeric {n : ℕ} {M x : ℤ} (hm : 640000≤M)
    (lo : 5020020*M^2 ≤ 2000000*(n:ℤ)) (hi : 2000000*(n:ℤ) ≤ 5030045*M^2)
    (hleft : -M≤x) (hright : x≤M) :
    0 < residual n x ∧
    ((10*x ≤ -M ∨ M≤10*x) → 100*residual n x ≤ 499*M^2) ∧
    ((10*x ≤ -(9*M) ∨ 9*M≤10*x) → 400*residual n x ≤ 499*M^2) := by
  have hu : x^2 ≤ M^2 := by
    nlinarith only [mul_nonneg (by omega : 0≤M-x) (by omega : 0≤M+x)]
  have hh : 640000*M ≤ M^2 := by
    nlinarith only [mul_nonneg (by omega : 0≤M) (by omega : 0≤M-640000)]
  unfold residual
  refine ⟨?_,?_,?_⟩
  · nlinarith only [lo,hu,hh,hleft,hm]
  · intro h
    have hlow := lower_sq (by omega : 0≤M) h
    nlinarith only [hi,hlow,hh,hright,hm]
  · intro h
    have hlow := lower_sq (by omega : 0≤9*M) h
    nlinarith only [hi,hlow,hh,hright,hm]

private theorem from_divisor {n q : ℕ} {x : ℤ} (hq : 0<q) (hp : practical q)
    (hs : 499*q ≤ 200*σ 1 q) (hd : 2*(q:ℤ) ∣ residual n x)
    (hpos : 0 < residual n x) (hhi : 100*residual n x ≤ 499*(q:ℤ)^2) :
    ∃ t : ℕ, q∣t ∧ 0<t ∧ practical t ∧ (n:ℤ)=(t:ℤ)+G x := by
  obtain ⟨j,hj⟩ := hd
  have hqi : 0<(q:ℤ) := by exact_mod_cast hq
  have hjpos : 0<j := pos_of_mul_pos_right (hj ▸ hpos) (by positivity)
  have hsi : 499*(q:ℤ) ≤ 200*(σ 1 q:ℕ) := by exact_mod_cast hs
  have hbound : j ≤ (σ 1 q:ℕ) := by
    apply le_of_mul_le_mul_left (a:=200*(q:ℤ)) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hsi hqi.le, hhi, hj,
      congrArg (100*·) hj]
  let u := j.toNat
  have hu : (u:ℤ)=j := Int.toNat_of_nonneg hjpos.le
  have hu0 : 0<u := by omega
  have hut : u≤σ 1 q+1 := by omega
  refine ⟨q*u,dvd_mul_right q u,Nat.mul_pos hq hu0,practical_mul_sigma hp hq hu0 hut,?_⟩
  rw [Nat.cast_mul,hu]
  unfold residual at hj
  unfold G
  have hformula : x*(5*x-3) = 2*((n:ℤ)-(q:ℤ)*j) := by linarith
  rw [hformula]
  omega

private theorem shift_dvd {n d : ℕ} {k t : ℤ} (hr : 2*((2*d:ℕ):ℤ) ∣ residual n k) :
    2*(d:ℤ) ∣ residual n (k+((2*d:ℕ):ℤ)*t) := by
  obtain ⟨z,hz⟩ := hr
  push_cast at hz ⊢
  refine ⟨2*z-t*(10*k+10*(d:ℤ)*t-3),?_⟩
  unfold residual at hz ⊢
  linear_combination hz

/-- A centered root gives a practical complement, keeping its parity. The output retains
the modulus and the signed index bounds needed to count many distinct representations. -/
theorem centered_root {n d : ℕ} (hm : 640000 ≤ 2*d)
    (hp : practical (2*d)) (hp' : practical d)
    (hs : 499*(2*d) ≤ 200 * σ 1 (2*d)) (hs' : 499*d ≤ 200*σ 1 d)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2)
    (k : ℤ) (hl : -((2*d:ℕ):ℤ) ≤ k) (hu : k ≤ ((2*d:ℕ):ℤ))
    (hr : 2*((2*d:ℕ):ℤ) ∣ residual n k) :
    ∃ x : ℤ, ∃ q t : ℕ, x%2 = k%2 ∧ -((2*d:ℕ):ℤ) ≤ x ∧ x ≤ ((2*d:ℕ):ℤ) ∧
        (q=2*d ∨ q=d) ∧ q∣t ∧ 0<t ∧ practical t ∧ (n:ℤ)=(t:ℤ)+G x := by
  let M : ℤ := ((2*d:ℕ):ℤ)
  have hM : 640000 ≤ M := by dsimp [M]; exact_mod_cast hm
  have hd : 0<d := by omega
  change -M≤k at hl
  change k≤M at hu
  by_cases h : 10*k≤ -M ∨ M≤10*k
  · have hb := numeric hM lo hi hl hu
    obtain ⟨t,ht⟩ := from_divisor (by omega) hp hs hr hb.1 (hb.2.1 h)
    exact ⟨k,2*d,t,rfl,hl,hu,Or.inl rfl,ht⟩
  · obtain ⟨t,hl',hu',hfar⟩ : ∃ t : ℤ, -M≤k+M*t ∧ k+M*t≤M ∧
        (10*(k+M*t) ≤ -(9*M) ∨ 9*M≤10*(k+M*t)) := by
      by_cases hk : 0≤k
      · refine ⟨-1,?_,?_,Or.inl ?_⟩ <;> simp only [mul_neg_one] <;> omega
      · refine ⟨1,?_,?_,Or.inr ?_⟩ <;> simp only [mul_one] <;> omega
    have hb := numeric hM lo hi hl' hu'
    have he : M=2*(d:ℤ) := by simp [M]
    have hh := hb.2.2 hfar
    have hh' : 100*residual n (k+M*t) ≤ 499*(d:ℤ)^2 := by nlinarith only [hh,he,congrArg (·^2) he]
    obtain ⟨u,hut⟩ := from_divisor hd hp' hs' (shift_dvd (t:=t) hr) hb.1 hh'
    refine ⟨k+M*t,d,u,?_,hl',hu',Or.inr rfl,hut⟩
    rw [he,mul_assoc,Int.add_mul_emod_self_left]

/-- Smooth moduli in the annulus give two genuinely different heptagonal indices. -/
theorem two_representations {n a b : ℕ} (ha : 9≤a) (hb : 4≤b)
    (d : ℕ) (hdef : d=2^a*5^b)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2)
    (roots : ∀ e : Fin 2, ∃ k : ℤ, k%2=e.val ∧ -((2*d:ℕ):ℤ) ≤ k ∧
         k ≤ ((2*d:ℕ):ℤ) ∧ 2*((2*d:ℕ):ℤ) ∣ residual n k) :
    ∃ x y : ℤ, x≠y ∧ witness n x ∧ witness n y := by
  have h1 := smooth ha hb
  have h2 := smooth (a:=a+1) (by omega) hb
  have hdouble : 2^(a+1)*5^b = 2*d := by rw [hdef,pow_succ]; ring
  rw [←hdef] at h1
  rw [hdouble] at h2
  have hl := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ha)
      (Nat.pow_le_pow_right (by decide : 0<5) hb)
  have hm : 640000≤2*d := by rw [hdef]; omega
  have H (e : Fin 2) : ∃ x : ℤ, x%2=e.val ∧ witness n x := by
    obtain ⟨k,hk,hkl,hku,hr⟩ := roots e
    obtain ⟨x,q,t,he,_,_,_,_,ht,hp,eq⟩ := centered_root hm h2.1 h1.1 h2.2 h1.2 lo hi k hkl hku hr
    exact ⟨x,he.trans hk,t,ht,hp,eq⟩
  obtain ⟨x,hx,hrx⟩ := H 0
  obtain ⟨y,hy,hry⟩ := H 1
  exact ⟨x,y,by rintro rfl; omega,hrx,hry⟩

end HeptagonalAnnulus

namespace HeptagonalAnnulus

private def Raw (n : ℕ) (q : ℤ) (e : Fin 2) : Prop :=
  ∃ k : ℤ, k%2 = e.val ∧ q ∣ residual n k

private theorem start (n : ℕ) (e : Fin 2) : Raw n 2 e := by
  fin_cases e
  · exact ⟨0,by decide,(n:ℤ),by unfold residual; ring⟩
  · exact ⟨1,by decide,(n:ℤ)-1,by unfold residual; ring⟩

private theorem lift_two {n : ℕ} {q : ℤ} {e : Fin 2} (hq : 2∣q) (old : Raw n q e) :
    Raw n (2*q) e := by
  obtain ⟨k,hk,v,hv⟩ := old
  obtain ⟨d,hd⟩ := hq
  refine ⟨k+q*v,?_,v*(2-5*k-5*d*v),?_⟩
  · rw [hd,mul_assoc,Int.add_mul_emod_self_left,hk]
  · unfold residual at hv ⊢
    rw [hd] at hv ⊢
    linear_combination hv

private theorem lift_five {n : ℕ} {q : ℤ} {e : Fin 2} (old : Raw n q e) :
    Raw n (q*5) e := by
  obtain ⟨k,hk,v,hv⟩ := old
  refine ⟨k+2*(q*(-v)),?_, -v+4*k*v-4*q*v^2,?_⟩
  · rw [Int.add_mul_emod_self_left,hk]
  · unfold residual at hv ⊢
    linear_combination hv

private theorem raw_smooth (n a b : ℕ) (e : Fin 2) : Raw n (2*(2:ℤ)^a*5^b) e := by
  have two (i : ℕ) : Raw n (2*(2:ℤ)^i) e := by
    induction i with
    | zero => simpa using start n e
    | succ i ih =>
      have hh := lift_two (dvd_mul_right 2 ((2:ℤ)^i)) ih
      rwa [show 2*(2:ℤ)^(i+1)=2*(2*2^i) by rw [pow_succ]; ring]
  induction b with
  | zero => simpa using two a
  | succ b ih =>
    have hh := lift_five ih
    rwa [pow_succ,←mul_assoc]

/-- Both parities have a centered polynomial root modulo twice the smooth modulus. -/
theorem centered_roots (n a b : ℕ) (d : ℕ) (hdef : d=2^a*5^b) (e : Fin 2) :
    ∃ k : ℤ, k%2=e.val ∧ -((2*d:ℕ):ℤ) ≤ k ∧
      k ≤ ((2*d:ℕ):ℤ) ∧ 2*((2*d:ℕ):ℤ) ∣ residual n k := by
  let M : ℤ := ((2*d:ℕ):ℤ)
  have hm : 0 < M := by simp only [M,hdef, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; positivity
  have H := raw_smooth n (a+1) b e
  have hq : 2*(2:ℤ)^(a+1)*5^b=2*M := by simp [M,hdef,pow_succ]; ring
  rw [hq] at H
  obtain ⟨j,hj,v,hv⟩ := H
  let k := (j+M)%(2*M)-M
  let c := (j+M)/(2*M)
  have he : j=k+2*M*c := by
    have hem := Int.emod_add_mul_ediv (j+M) (2*M)
    dsimp [k,c]
    linarith
  have hl := Int.emod_nonneg (j+M) (by positivity : 2*M ≠ 0)
  have hu := Int.emod_lt_of_pos (j+M) (by positivity : 0<2*M)
  refine ⟨k,?_,by change -M≤k; dsimp [k]; omega,by change k≤M; dsimp [k]; omega,
    v+c*(10*k+10*M*c-3),?_⟩
  · calc
      k%2 = (k+2*M*c)%2 := by rw [mul_assoc,Int.add_mul_emod_self_left]
      _ = e.val := he ▸ hj
  · change residual n k = 2*M*_
    unfold residual at hv ⊢
    rw [he] at hv
    clear_value k c
    linear_combination hv

/-- The exact annulus gives two representations, without any hypotheses on the discriminant. -/
theorem annulus_witnesses {n a b : ℕ} (ha : 9≤a) (hb : 4≤b)
    (d : ℕ) (hdef : d=2^a*5^b)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2) :
    ∃ x y : ℤ, x≠y ∧ witness n x ∧ witness n y :=
  two_representations ha hb d hdef lo hi (centered_roots n a b d hdef)

private theorem twice_G (k : ℤ) : 2*G k=k*(5*k-3) := by
  have he : (k*(5*k-3))%2=0 := by
    rw [Int.mul_emod k (5*k-3), Int.sub_emod (5*k) 3, Int.mul_emod 5 k]
    have h := Int.emod_nonneg k (by decide : (2:ℤ)≠0)
    have h' := Int.emod_lt_of_pos k (by decide : (0:ℤ)<2)
    rcases (show k%2=0 ∨ k%2=1 by omega) with h|h <;> rw [h] <;> decide
  unfold G
  omega

/-- Distinct signed indices give distinct polygonal summands and hence different complements. -/
theorem G_injective : Function.Injective G := by
  intro x y h
  have hprod : (x-y)*(5*(x+y)-3)=0 := by
    linear_combination (twice_G y) - (twice_G x) + 2*h
  rcases mul_eq_zero.mp hprod with h|h <;> omega

theorem distinct_complements {n a b : ℕ} (ha : 9≤a) (hb : 4≤b)
    (d : ℕ) (hdef : d=2^a*5^b)
    (lo : 5020020*((2*d:ℕ):ℤ)^2 ≤ 2000000*(n:ℤ))
    (hi : 2000000*(n:ℤ) ≤ 5030045*((2*d:ℕ):ℤ)^2) :
    ∃ (x y : ℤ) (t u : ℕ), x≠y ∧ t≠u ∧ 0<t ∧ 0<u ∧
      PracticalComplements.practical t ∧ PracticalComplements.practical u ∧
      (n:ℤ)=(t:ℤ)+G x ∧ (n:ℤ)=(u:ℤ)+G y := by
  obtain ⟨x,y,hxy,⟨t,ht,pt,ex⟩,u,hu,pu,ey⟩ := annulus_witnesses ha hb d hdef lo hi
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

end HeptagonalAnnulus

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

theorem smoothSigma_eq (a b : ℕ) : smoothSigma a b = σ 1 (2^a*5^b) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((by decide : Nat.Coprime 2 5).pow_left a).pow_right b)]
  have h2 := PracticalComplements.sigma_two_pow a
  have h5 : (σ 1 (5^b))*4+1=5^(b+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_five]
    exact geom_sum_mul_add (4:ℕ) (b+1)
  unfold smoothSigma
  congr 1
  · rw [pow_succ]; omega
  · omega

private theorem sigma_double_tail {m : ℕ} (hm : 0 < m) : 2*(σ 1 m)+1 ≤ σ 1 (2*m) := by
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

theorem dyadic_capacity (h : ℕ) {q : ℕ} (hq : 0 < q) :
    2^h*(σ 1 q+1) ≤ σ 1 (2^h*q)+1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hd := sigma_double_tail (m:=2^h*q) (by positivity)
    rw [show (2:ℕ)^(h+1)=2*2^h by rw [pow_succ]; ring,mul_assoc,mul_assoc]
    omega

private theorem mono_quad {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) :
    5*a^2-3*a ≤ 5*b^2-3*b := by
  by_cases hz : b=0
  · have : a=0 := by omega
    simp [hz,this]
  · have hh := mul_nonneg (by omega : 0 ≤ b-a) (by omega : 0 ≤ 5*(b+a)-3)
    nlinarith only [hh]

/-- An interval certified at one scale controls both signs after every dyadic dilation. -/
theorem radial_bounds {n : ℕ} {s l h r q cap k : ℤ} (hs : 1 ≤ s) (hr : 0 ≤ r)
    (lo : 5*(s*l)^2 ≤ 2*(n:ℤ)) (hi : 2*(n:ℤ) ≤ 5*(s*h)^2)
    (coeff : 5*h^2+3*r ≤ 5*r^2+2*q*cap)
    (inner : s*r ≤ |k|) (outer : |k| ≤ s*(l-1)) :
    0 < residual n k ∧ residual n k ≤ 2*(s*q)*(s*cap) := by
  have hu : |k|+1 ≤ s*l := by nlinarith only [outer,hs]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |k|+1) hu 2
  have hcorr := mul_nonneg (mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ s-1)) hr
  have hmono := mono_quad (a:=s*r) (b:=|k|) (by positivity) inner
  have hscale := mul_le_mul_of_nonneg_right coeff (sq_nonneg s)
  have hsqk : |k|^2=k^2 := sq_abs k
  have h1 := neg_abs_le k
  have h2 := le_abs_self k
  have h3 := abs_nonneg k
  unfold residual
  constructor
  · nlinarith only [hsq,lo,hsqk,h1,h3]
  · nlinarith only [hi,hscale,hmono,hcorr,hsqk,h2]

theorem witness_of_capacity {n q : ℕ} {k : ℤ} (hq : 0 < q) (p : practical q)
    (hd : 2*(q:ℤ) ∣ residual n k) (hp : 0 < residual n k)
    (hu : residual n k ≤ 2*(q:ℤ)*((σ 1 q:ℕ)+1)) : witness n k := by
  obtain ⟨j,hj⟩ := hd
  have hqi : 0 < (q:ℤ) := by exact_mod_cast hq
  have hjp : 0 < j := pos_of_mul_pos_right (hj ▸ hp) (by positivity)
  rw [hj] at hu
  have hbound := le_of_mul_le_mul_left hu (by positivity : 0 < 2*(q:ℤ))
  let t := j.toNat
  have ht : (t:ℤ)=j := Int.toNat_of_nonneg hjp.le
  have htn : 0 < t := by omega
  refine ⟨q*t,Nat.mul_pos hq htn,practical_mul_sigma p hq htn (by omega),?_⟩
  rw [Nat.cast_mul,ht]
  unfold residual at hj
  unfold G
  rw [show k*(5*k-3)=2*((n:ℤ)-(q:ℤ)*j) by linarith]
  omega

end HeptagonalAnnulus

namespace HeptagonalAnnulus

private noncomputable def step : ℝ := (2:ℝ)^1493 / 5^643

private theorem step_bounds :
    1 < step ∧ 1002*step ≤ 1003 ∧ 2 ≤ step^8192 := by
  have dpos : (0:ℝ)<5^643 := by positivity
  have small : (8193:ℕ)*5^643 ≤ 8192*2^1493 := by decide +kernel
  have large : (1002:ℕ)*2^1493 ≤ 1003*5^643 := by decide +kernel
  have small' : (8193:ℝ)*5^643 ≤ 8192*2^1493 := by exact_mod_cast small
  have large' : (1002:ℝ)*2^1493 ≤ 1003*5^643 := by exact_mod_cast large
  have lower : 1+(1:ℝ)/8192 ≤ step := by
    apply (le_div_iff₀ dpos).2
    rw [show (1:ℝ)+1/8192=8193/8192 by norm_num,div_mul_eq_mul_div]
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [mul_comm (2^1493 : ℝ)] using small')
  have upper : 1002*step ≤ 1003 := by
    unfold step
    rw [←mul_div_assoc]
    exact (div_le_iff₀ dpos).2 large'
  refine ⟨lt_of_lt_of_le (by norm_num) lower,upper,?_⟩
  calc
    (2:ℝ) = 1+(8192:ℕ)*((1:ℝ)/8192) := by norm_num
    _ ≤ (1+(1:ℝ)/8192)^8192 := one_add_mul_le_pow (by norm_num) 8192
    _ ≤ step^8192 := pow_le_pow_left₀ (by norm_num) lower _

/-- One short geometric progression covers an octave. Doubling covers every later octave. -/
private theorem octave {g B R : ℝ} (hg : 1<g) (hover : 1002*g≤1003)
    (hfull : 2≤g^8192) (hB : 0<B) (hR : 1002*B≤1000*R) :
    ∃ t j : ℕ, j ≤ 8192 ∧
      1002*(B*((2:ℝ)^t*g^j)) ≤ 1000*R ∧ 1000*R ≤ 1003*(B*((2:ℝ)^t*g^j)) := by
  let Z := 1000*R/(1002*B)
  have hgpos : 0<g := lt_trans zero_lt_one hg
  have hd : 0<1002*B := by positivity
  have hZ : 1≤Z := (one_le_div hd).2 hR
  obtain ⟨t,ht,ht'⟩ := exists_nat_pow_near hZ (by norm_num : (1:ℝ)<2)
  have htpos : 0<(2:ℝ)^t := by positivity
  have hq : 1≤ Z/(2:ℝ)^t := (one_le_div htpos).2 ht
  have hq' : Z/(2:ℝ)^t < 2 := (div_lt_iff₀ htpos).2 (by simpa [pow_succ,mul_comm] using ht')
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hq hg
  have hjmax : j ≤ 8192 := by
    by_contra! h
    have hle := pow_le_pow_right₀ hg.le h.le
    linarith only [hfull,hle,hj,hq']
  have ll := (le_div_iff₀ hd).1 ((le_div_iff₀ htpos).1 hj)
  have hh := (div_lt_iff₀ hd).1 ((div_lt_iff₀ htpos).1 hj')
  refine ⟨t,j,hjmax,?_,?_⟩
  · calc
      1002*(B*((2:ℝ)^t*g^j)) = g^j*(2:ℝ)^t*(1002*B) := by ring
      _ ≤ 1000*R := ll
  · calc
      1000*R ≤ g^(j+1)*(2:ℝ)^t*(1002*B) := hh.le
      _ = (1002*g)*(B*((2:ℝ)^t*g^j)) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hover (by positivity)

/-- One exchange removes 643 factors of 5 and replaces them by 1493 factors of 2. -/
private theorem exchange (j K t : ℕ) (hj : j≤K) (A B : ℝ) (hB : B ≠ 0) :
    (2*A^9*B^(4+643*K))*(A^t*(A^1493/B^643)^j) =
      2*(A^(9+t+1493*j)*B^(4+643*(K-j))) := by
  have hsplit : 4+643*K=(4+643*(K-j))+643*j := by omega
  rw [hsplit,pow_add B,div_pow,←pow_mul,←pow_mul,pow_add A (9+t),pow_add A 9]
  field_simp

/-- The initial radius scale is explicit; the large exponent is never numerically expanded. -/
noncomputable def initialScale : ℝ := 2*(2:ℝ)^9*5^(4+643*8192)

theorem smooth_annuli {R : ℝ} (hR : 1002*initialScale ≤ 1000*R) :
    ∃ a b : ℕ, 9≤a ∧ 4≤b ∧
      1002*(2*((2:ℝ)^a*5^b)) ≤ 1000*R ∧
      1000*R ≤ 1003*(2*((2:ℝ)^a*5^b)) := by
  have H := step_bounds
  have hpos : 0 < initialScale := by unfold initialScale; positivity
  obtain ⟨t,j,hj,lo,hi⟩ := octave H.1 H.2.1 H.2.2 hpos hR
  have E := exchange j 8192 t hj (2:ℝ) (5:ℝ) (by norm_num)
  change initialScale*(2^t*step^j)=_ at E
  rw [E] at lo hi
  exact ⟨9+t+1493*j,4+643*(8192-j),by omega,by omega,lo,hi⟩

def TwoPractical (n : ℕ) : Prop :=
  ∃ (x y : ℤ) (t u : ℕ), x≠y ∧ t≠u ∧ 0<t ∧ 0<u ∧
    PracticalComplements.practical t ∧ PracticalComplements.practical u ∧
    (n:ℤ)=(t:ℤ)+G x ∧ (n:ℤ)=(u:ℤ)+G y

/-- An explicit sufficient threshold for two different positive practical complements. -/
theorem two_practical_of_large {n : ℕ} (hlower : 5*(1002*initialScale)^2 ≤ 2000000*(n:ℝ)) :
    TwoPractical n := by
  let U := 1002*initialScale
  have hn' : 5*U^2 ≤ 2000000*(n:ℝ) := hlower
  let R := Real.sqrt (2*(n:ℝ)/5)
  have hsq : R^2=2*(n:ℝ)/5 := Real.sq_sqrt (by positivity)
  have hR : 0≤R := Real.sqrt_nonneg _
  have hr : U≤1000*R := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    nlinarith only [hsq,hn']
  obtain ⟨a,b,ha,hb,hl,hu⟩ := smooth_annuli hr
  let d : ℕ := 2^a*5^b
  have hm : ((2*d:ℕ):ℝ)=2*((2:ℝ)^a*5^b) := by simp [d]
  rw [←hm] at hl hu
  have hll := pow_le_pow_left₀ (by positivity) hl 2
  have huu := pow_le_pow_left₀ (by positivity) hu 2
  have low : (5020020:ℝ)*((2*d:ℕ):ℝ)^2≤2000000*(n:ℝ) := by nlinarith only [hll,hsq]
  have high : (2000000:ℝ)*(n:ℝ)≤5030045*((2*d:ℕ):ℝ)^2 := by nlinarith only [huu,hsq]
  exact distinct_complements ha hb d rfl (by exact_mod_cast low) (by exact_mod_cast high)

/-- Every sufficiently large integer has two different positive practical complements. -/
theorem eventual_two_practical : ∃ N : ℕ, ∀ n : ℕ, N≤n → TwoPractical n := by
  obtain ⟨N,hN⟩ := exists_nat_ge (5*(1002*initialScale)^2 / 2000000)
  refine ⟨N,fun n hn => two_practical_of_large ?_⟩
  have h := hN.trans (show (N:ℝ)≤(n:ℝ) by exact_mod_cast hn)
  simpa only [mul_comm _ (2000000:ℝ)] using (div_le_iff₀ (by norm_num)).mp h

end HeptagonalAnnulus

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

private theorem residual_congr {w x y : ℤ} (n : ℕ) (h : x ≡ y [ZMOD w]) :
    residual n x ≡ residual n y [ZMOD w] :=
  Int.ModEq.rfl.sub (h.mul ((h.mul_left 5).sub Int.ModEq.rfl))

/-- Pick a root of the desired parity in a single positive master period. -/
private theorem master_phase (n a b : ℕ) (E : Fin 2) {m : ℕ} (hm : m=2^a*5^b) :
    ∃ z : ℤ, 0 ≤ z ∧ z < 2*(m:ℤ) ∧ z%2=E.val ∧ 2*(m:ℤ) ∣ residual n z := by
  have hm0 : 0 < (m:ℤ) := by rw [hm]; positivity
  let W := 2*(m:ℤ)
  obtain ⟨y,hy,_,_,hd⟩ := centered_roots n a b m hm E
  have hsub : W ∣ 2*((2*m:ℕ):ℤ) := by
    have hw : ((2*m:ℕ):ℤ)=W := by simp [W]
    rw [hw]
    exact dvd_mul_left W 2
  have hmod := Int.mod_modEq y W
  have parity : y%W ≡ y [ZMOD 2] := hmod.of_dvd (dvd_mul_right 2 (m:ℤ))
  exact ⟨y%W,Int.emod_nonneg _ (by dsimp [W]; positivity),
    Int.emod_lt_of_pos _ (by positivity),parity.eq.trans hy,
    (residual_congr n hmod).dvd_iff.2 (hsub.trans hd)⟩

private theorem band_one {lo hi A F h n : ℕ} (hlo : 0 < lo) (hband : TailBand lo hi A F)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) (E : Fin 2) :
    ∃ k : ℤ, k%2=E.val ∧ witness n k := by
  let s : ℕ := 2^h
  let Q : ℕ := 2^A*5^F
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hsI : (1:ℤ) ≤ s := by exact_mod_cast hs
  have big : s*Q=2^(h+A)*5^F := by dsimp [s,Q]; rw [pow_add]; ring
  obtain ⟨z,hz,hz',he,hd⟩ := master_phase n (h+A) F E big
  let x : ℝ := (z:ℝ)/s
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hz) hsR.le
  have hx' : x ≤ 2*(Q:ℝ) := by
    apply (div_le_iff₀ hsR).2
    have hh : (z:ℝ) < 2*(s*Q:ℕ) := by exact_mod_cast hz'
    push_cast at hh
    linarith only [hh]
  obtain ⟨a,b,r,j,ha,ha',hb,coef,lower,upper⟩ := hband x hx hx'
  let q : ℕ := 2^a*5^b
  have hq : 0 < q := by dsimp [q]; positivity
  let m : ℕ := s*q
  have hm : 0 < m := Nat.mul_pos hs hq
  have hqq : q ∣ Q := Nat.mul_dvd_mul (pow_dvd_pow 2 ha') (pow_dvd_pow 5 hb)
  have hdv : 2*(m:ℤ) ∣ 2*((s*Q:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left s hqq)
  let k : ℤ := z-2*(m:ℤ)*j
  have hc : k ≡ z [ZMOD 2*(m:ℤ)] := Int.modEq_iff_dvd.2 ⟨j,by dsimp [k]; ring⟩
  have hk : 2*(m:ℤ) ∣ residual n k := (residual_congr n hc).dvd_iff.2 (hdv.trans hd)
  have parity : k ≡ z [ZMOD 2] := hc.of_dvd (dvd_mul_right 2 (m:ℤ))
  refine ⟨k,parity.eq.trans he,?_⟩
  have rel : (k:ℝ)=(s:ℝ)*(x-2*(q:ℝ)*(j:ℝ)) := by
    dsimp [k,x,m]
    push_cast
    field_simp
  have ab : ((|k|:ℤ):ℝ)=(s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| := by
    rw [Int.cast_abs,rel,abs_mul,abs_of_pos hsR]
  have ablo : (s:ℤ)*r ≤ |k| := by
    have hhh := mul_le_mul_of_nonneg_left lower hsR.le
    change (s:ℝ)*r ≤ (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| at hhh
    rw [←ab] at hhh
    exact_mod_cast hhh
  have abhi : |k| ≤ (s:ℤ)*((lo:ℤ)-1) := by
    have hhh := mul_le_mul_of_nonneg_left upper hsR.le
    change (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| ≤ (s:ℝ)*((lo-1:ℕ):ℝ) at hhh
    rw [←ab,Nat.cast_sub (by omega : 1 ≤ lo),Nat.cast_one] at hhh
    exact_mod_cast hhh
  let cap := smoothSigma a b+1
  have hh := radial_bounds (n:=n) (s:=(s:ℤ)) (l:=(lo:ℤ)) (h:=(hi:ℤ)) (r:=(r:ℤ))
    (q:=(q:ℤ)) (cap:=(cap:ℤ)) hsI (by positivity) (by exact_mod_cast low)
    (by exact_mod_cast high) (by exact_mod_cast coef) ablo abhi
  have hcap : s*cap ≤ σ 1 m+1 := by
    dsimp [cap]
    rw [smoothSigma_eq]
    exact dyadic_capacity h hq
  have hicap : (s:ℤ)*(cap:ℤ) ≤ ((σ 1 m:ℕ):ℤ)+1 := by exact_mod_cast hcap
  have hm' : m=2^(h+a)*5^b := by dsimp [m,q,s]; rw [pow_add]; ring
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ h+a)
  have pm : practical m := hm' ▸ practical_base (h+a) b 5 (by decide) (by omega)
  apply witness_of_capacity hm pm hk hh.1
  have hz1 : (m:ℤ)=(s:ℤ)*q := by simp [m]
  have hmid : residual n k ≤ 2*(m:ℤ)*((s:ℤ)*(cap:ℤ)) := by
    simpa only [←hz1] using hh.2
  exact hmid.trans (mul_le_mul_of_nonneg_left hicap (by positivity : 0 ≤ 2*(m:ℤ)))

/-- A complete phase certificate for one seed band works for every dyadic dilation. -/
theorem tail_band_sound {lo hi A F h n : ℕ} (hlo : 0 < lo) (hband : TailBand lo hi A F)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) : TwoPractical n := by
  obtain ⟨x,hx,t,ht,pt,ex⟩ := band_one hlo hband low high 0
  obtain ⟨y,hy,u,hu,pu,ey⟩ := band_one hlo hband low high 1
  have hxy : x≠y := by rintro rfl; omega
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

end HeptagonalAnnulus

namespace HeptagonalAnnulus

/-- Every integer unit interval of the indicated radial range lies in one verified seed band. -/
def SeedCover (L H : ℕ) : Prop :=
  ∀ i : ℕ, L ≤ i → i < H →
    ∃ lo hi A F : ℕ, 0 < lo ∧ lo ≤ i ∧ i < hi ∧ TailBand lo hi A F

theorem SeedCover.of_band {lo hi A F : ℕ} (hp : 0 < lo) (H : TailBand lo hi A F) :
    SeedCover lo hi := fun _ hl hh => ⟨lo,hi,A,F,hp,hl,hh,H⟩

theorem SeedCover.join {a b c : ℕ} (left : SeedCover a b) (right : SeedCover b c) :
    SeedCover a c := by
  intro i h1 h2
  by_cases h : i < b
  · exact left i h1 h
  · exact right i (by omega) h2

/-- The integer square root selects the correct seed and scale without rounding a real endpoint. -/
theorem octave_to_tail {B n : ℕ} (hB : 0 < B) (H : SeedCover B (2*B))
    (hn : 5*B^2 ≤ 2*n) : TwoPractical n := by
  let R := Nat.sqrt (2*n/5)
  have hBR : B ≤ R := Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le (by decide : 0 < 5)).2
    (by simpa only [Nat.mul_comm _ 5] using hn))
  have hx : 1 ≤ R/B := (Nat.le_div_iff_mul_le hB).2 (by simpa using hBR)
  obtain ⟨h,hl,hu⟩ := exists_nat_pow_near hx (by decide : (1:ℕ) < 2)
  let s : ℕ := 2^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hlow : B ≤ R/s := (Nat.le_div_iff_mul_le hs).2 (by
    simpa only [Nat.mul_comm B s] using (Nat.le_div_iff_mul_le hB).1 hl)
  have hhi : R/s < 2*B := (Nat.div_lt_iff_lt_mul hs).2 (by
    have hh := (Nat.div_lt_iff_lt_mul hB).1 hu
    dsimp [s]
    simpa only [pow_succ, Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh)
  obtain ⟨lo,hi,A,F,hlo,hli,hiu,hband⟩ := H (R/s) hlow hhi
  have hsl : s*lo ≤ R := by
    simpa only [Nat.mul_comm lo s] using (Nat.le_div_iff_mul_le hs).1 hli
  have hsh : R < s*hi := by
    simpa only [Nat.mul_comm hi s] using (Nat.div_lt_iff_lt_mul hs).1 hiu
  have ls := (Nat.le_div_iff_mul_le (by decide : 0 < 5)).1 (Nat.le_sqrt'.1 hsl)
  have us := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).1 (Nat.sqrt_lt'.1 hsh)
  exact tail_band_sound (h:=h) hlo hband (by simpa only [Nat.mul_comm _ 5] using ls)
    (by simpa only [Nat.mul_comm _ 5] using us.le)

theorem ten_pow_23 {n : ℕ} (bands : SeedCover 200000000000 400000000000)
    (hn : 10^23 ≤ n) : TwoPractical n :=
  octave_to_tail (B:=200000000000) (by decide) bands (by omega)

end HeptagonalAnnulus

namespace HeptagonalAnnulus

open OMA.S_oeis_a336431

/-- The signed generalized heptagonal number dominates the absolute index. -/
theorem abs_le_heptagonal (k : ℤ) : |k| ≤ G k := by
  unfold G
  apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ) < 2)).2
  by_cases h : 0 ≤ k
  · rw [abs_of_nonneg h]
    rcases h.eq_or_lt with rfl | hp
    · norm_num
    · nlinarith [mul_nonneg h (by omega : 0 ≤ k-1)]
  · rw [abs_of_neg (by omega : k < 0)]
    nlinarith [sq_nonneg k]

theorem heptagonalIndices_finite (n : ℕ) : (heptagonalIndices n).Finite := by
  apply (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset
  rintro k ⟨t,ht,he⟩
  change (n:ℤ) = (t:ℤ) + G k at he
  apply abs_le.mp
  exact (abs_le_heptagonal k).trans (by omega)

theorem two_le_ncard {n : ℕ} (h : TwoPractical n) :
    2 ≤ (heptagonalIndices n).ncard := by
  obtain ⟨x,y,t,u,hxy,_,ht,hu,pt,pu,ex,ey⟩ := h
  exact (Set.one_lt_ncard (heptagonalIndices_finite n)).2
    ⟨x,⟨t,⟨ht,pt⟩,ex⟩,y,⟨u,⟨hu,pu⟩,ey⟩,hxy⟩

theorem large_c1_count {n : ℕ} (bands : SeedCover 200000000000 400000000000)
    (hn : 10^23 ≤ n) : 2 ≤ (heptagonalIndices n).ncard :=
  two_le_ncard (ten_pow_23 bands hn)

end HeptagonalAnnulus

namespace HeptagonalAnnulus.Sweep

structure Row where
  step : ℤ
  left : ℤ
  right : ℤ
deriving Repr, DecidableEq

abbrev Hole := ℤ × ℤ

/-- An interval covers this phase and all its translates by the current period. -/
def Good (W : ℝ → Prop) (P l r : ℤ) : Prop :=
  ∀ x : ℝ, (l:ℝ) ≤ x → x < (r:ℝ) → ∀ j : ℤ, W (x+(P*j:ℤ))

def SoundRow (W : ℝ → Prop) (P : ℤ) (s : Row) : Prop :=
  ∀ j : ℤ, Good W P (s.left+s.step*j) (s.right+s.step*j)

def tip (s : Row) (x : ℤ) : ℤ :=
  let j := (x-s.left)/s.step
  if s.left+s.step*j ≤ x then s.right+s.step*j else x

def nextStart (s : Row) (x : ℤ) : ℤ :=
  s.left+s.step*((x-s.left)/s.step+1)

def reach (x : ℤ) : List Row → ℤ
  | [] => x
  | s::ss => max (tip s x) (reach x ss)

def nextEdge (x stop : ℤ) : List Row → ℤ
  | [] => stop
  | s::ss => min (nextStart s x) (nextEdge x stop ss)

theorem good_empty {W P l r} (h : r ≤ l) : Good W P l r := by
  intro x hx hr
  exact False.elim ((not_lt_of_ge hx) (lt_of_lt_of_le hr (by exact_mod_cast h)))

theorem reach_good {W P x ss} (hs : ∀ s∈ss, SoundRow W P s) :
    Good W P x (reach x ss) := by
  induction ss with
  | nil => exact good_empty le_rfl
  | cons s ss ih =>
    intro z hz hz' j
    change z < ((max (tip s x) (reach x ss):ℤ):ℝ) at hz'
    rw [Int.cast_max, lt_max_iff] at hz'
    rcases hz' with ha|hb
    · by_cases h : s.left+s.step*((x-s.left)/s.step) ≤ x
      · simp only [tip, h, if_true] at ha
        apply hs s (by simp) ((x-s.left)/s.step) z _ ha j
        exact le_trans (by exact_mod_cast h) hz
      · simp only [tip, h, if_false] at ha
        exact False.elim ((not_lt_of_ge hz) ha)
    · exact ih (fun u hu => hs u (by simp [hu])) z hz hb j

/-- Each gap in the output is deferred to the next power of five. -/
def scan (ss : List Row) : ℕ → ℤ → ℤ → Option (List Hole)
  | 0, x, stop => if stop ≤ x then some [] else none
  | n+1, x, stop =>
    if stop ≤ x then some [] else
    let far := reach x ss
    if x < far then scan ss n far stop else
    let cut := nextEdge x stop ss
    if x < cut then (scan ss n cut stop).map ((x,cut)::·) else none

theorem scan_good {W P ss} (hs : ∀ s∈ss, SoundRow W P s)
    (n : ℕ) {x stop gaps} (hscan : scan ss n x stop = some gaps)
    (hg : ∀ z ∈ gaps, Good W P z.1 z.2) : Good W P x stop := by
  induction n generalizing x gaps with
  | zero =>
    simp only [scan] at hscan
    split at hscan
    next h => exact good_empty h
    next => contradiction
  | succ n ih =>
    simp only [scan] at hscan
    split at hscan
    next h => exact good_empty h
    next h =>
      split at hscan
      next hf =>
        intro y hxy hys j
        by_cases hfront : y < (reach x ss:ℝ)
        · exact reach_good hs y hxy hfront j
        · exact ih hscan hg y (le_of_not_gt hfront) hys j
      next hf =>
        split at hscan
        next hc =>
          cases hnext : scan ss n (nextEdge x stop ss) stop with
          | none => simp [hnext] at hscan
          | some tail =>
            simp only [hnext, Option.map_some, Option.some.injEq] at hscan
            subst gaps
            intro y hxy hys j
            by_cases hcut : y < (nextEdge x stop ss:ℝ)
            · exact hg (x,nextEdge x stop ss) (by simp) y hxy hcut j
            · exact ih hnext (fun z hz => hg z (by simp [hz])) y (le_of_not_gt hcut) hys j
        next => contradiction

def cover (fuel : ℕ) : List (List Row) → ℤ → ℤ → ℤ → Bool
  | [], _, l, r => decide (r ≤ l)
  | ss::rest, P, l, r =>
    match scan ss fuel l r with
    | none => false
    | some holes =>
      holes.all fun z => (List.range 5).all fun j =>
        cover fuel rest (5*P) (z.1+(j:ℤ)*P) (z.2+(j:ℤ)*P)

def SoundBanks (W : ℝ → Prop) : ℤ → List (List Row) → Prop
  | _, [] => True
  | P, ss::rest => (∀ s∈ss, SoundRow W P s) ∧ SoundBanks W (5*P) rest

theorem cover_good {W fuel} (banks : List (List Row)) {P l r}
    (hs : SoundBanks W P banks) (hc : cover fuel banks P l r = true) :
    Good W P l r := by
  induction banks generalizing P l r with
  | nil => exact good_empty (by simpa [cover] using hc)
  | cons ss rest ih =>
    simp only [cover] at hc
    cases hscan : scan ss fuel l r with
    | none => simp [hscan] at hc
    | some holes =>
      simp only [hscan, List.all_eq_true, List.mem_range] at hc
      apply scan_good hs.1 fuel hscan
      intro z hz x hxl hxr m
      let j := (m%5).toNat
      have hj : (j:ℤ) = m%5 := by dsimp [j]; omega
      have hj5 : j<5 := by omega
      have decomp : m = (j:ℤ)+5*(m/5) := by omega
      have h := ih hs.2 (hc z hz j hj5) (x+((j:ℤ)*P:ℤ))
      have hl : ((z.1+(j:ℤ)*P:ℤ):ℝ) ≤ x+((j:ℤ)*P:ℤ) := by push_cast; linarith
      have hr : x+((j:ℤ)*P:ℤ) < ((z.2+(j:ℤ)*P:ℤ):ℝ) := by push_cast; linarith
      have hw := h hl hr (m/5)
      convert hw using 1
      push_cast
      have hm : (m:ℝ) = (j:ℝ)+5*(↑(m/5):ℝ) := by exact_mod_cast decomp
      rw [hm]
      ring

theorem all_real {W P} (hP : 0 < P) (h : Good W P 0 P) (x : ℝ) : W x := by
  let m : ℤ := ⌊x/(P:ℝ)⌋
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have hlow : (m:ℝ)*(P:ℝ) ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hhigh : x < ((m:ℝ)+1)*(P:ℝ) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hw := h (x-(m:ℝ)*P) (by norm_num; linarith) (by linarith) m
  convert hw using 1
  push_cast
  ring

end HeptagonalAnnulus.Sweep

namespace HeptagonalAnnulus.Sweep

def period (e f : ℕ) : ℤ := ((2*(2^e*5^f):ℕ):ℤ)

def admiss (hi e f r : ℕ) : Prop :=
  5*hi^2+3*r ≤ 5*r^2+2*(2^e*5^f)*(smoothSigma e f+1)

instance (hi e f r) : Decidable (admiss hi e f r) := inferInstanceAs (Decidable (_ ≤ _))

def inner (hi e f : ℕ) : ℕ :=
  let target := 5*hi^2-2*(2^e*5^f)*(smoothSigma e f+1)
  if target=0 then 0 else
    let r := (3+Nat.sqrt (9+20*target))/10
    if admiss hi e f r then r else r+1

def pieces (lo hi A F f e : ℕ) : List Row :=
  let r := inner hi e f
  let out := lo-1
  if 2≤e ∧ e≤A ∧ f≤F ∧ admiss hi e f r ∧ r≤out then
    if r=0 then [⟨period e f,-(out:ℤ),out⟩] else
      [⟨period e f,r,out⟩,⟨period e f,-(out:ℤ),-(r:ℤ)⟩]
  else []

private theorem interval_row {lo hi A F f e r : ℕ} {l u : ℤ}
    (he : 2≤e) (hA : e≤A) (hf : f≤F) (hr : admiss hi e f r)
    (habs : ∀ w : ℝ, (l:ℝ) ≤ w → w ≤ (u:ℝ) →
        (r:ℝ) ≤ |w| ∧ |w| ≤ ((lo-1:ℕ):ℝ)) :
    SoundRow (TailArc lo hi A F) (period A f) ⟨period e f,l,u⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA
  have hp : period A f = period e f * (2^d:ℤ) := by
    rw [hd]
    unfold period
    push_cast
    rw [pow_add]
    ring
  intro j x hxl hxu m
  change ((l + period e f*j:ℤ):ℝ) ≤ x at hxl
  change x < ((u + period e f*j:ℤ):ℝ) at hxu
  have hw := habs (x-((period e f*j:ℤ):ℝ))
    (by push_cast at *; linarith) (by push_cast at *; linarith)
  refine ⟨e,f,r,j+2^d*m,he,hA,hf,hr,?_⟩
  have ident : x+↑(period A f*m) - 2*((2^e*5^f:ℕ):ℝ)*(↑(j+2^d*m:ℤ):ℝ)
      = x-↑(period e f*j) := by
    rw [hp]
    unfold period
    push_cast
    ring
  rw [ident]
  exact hw

theorem pieces_sound {lo hi A F f e : ℕ} {s : Row} (hs : s ∈ pieces lo hi A F f e) :
    SoundRow (TailArc lo hi A F) (period A f) s := by
  unfold pieces at hs
  dsimp only at hs
  split at hs
  next h =>
    obtain ⟨he,hA,hf,hr,_⟩ := h
    split at hs
    next hzero =>
      simp only [List.mem_singleton] at hs
      subst s
      apply interval_row he hA hf hr
      intro w hl hu
      rw [hzero]
      constructor
      · simpa only [Nat.cast_zero] using (abs_nonneg w)
      · exact abs_le.mpr ⟨by simpa using hl, by simpa using hu⟩
    next hnonzero =>
      simp at hs
      rcases hs with rfl|rfl
      · apply interval_row he hA hf hr
        intro w hl hu
        have hpos : 0 ≤ w := le_trans (Nat.cast_nonneg (inner hi e f)) (by simpa using hl)
        rw [abs_of_nonneg hpos]
        exact ⟨by simpa using hl, by simpa using hu⟩
      · apply interval_row he hA hf hr
        intro w hl hu
        have hneg : w ≤ 0 := by push_cast at hu; have := (inner hi e f).cast_nonneg (α:=ℝ); linarith
        rw [abs_of_nonpos hneg]
        push_cast at *
        constructor <;> linarith
  next => simp at hs

def rows (lo hi A F f : ℕ) : List Row :=
  (List.range (A+1)).flatMap (pieces lo hi A F f)

def banks (lo hi A F : ℕ) : ℕ → ℕ → List (List Row)
  | _, 0 => []
  | f, n+1 => rows lo hi A F f :: banks lo hi A F (f+1) n

theorem banks_sound (lo hi A F f count : ℕ) :
    SoundBanks (TailArc lo hi A F) (period A f) (banks lo hi A F f count) := by
  induction count generalizing f with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro s hs
      obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hs
      exact pieces_sound he
    · have h : 5*period A f = period A (f+1) := by
        unfold period
        push_cast
        rw [pow_succ]
        ring
      rw [h]
      exact ih (f+1)

def bandCheck (fuel lo hi A F : ℕ) : Bool :=
  cover fuel (banks lo hi A F 0 (F+1)) (period A 0) 0 (period A 0)

theorem bandCheck_sound {fuel lo hi A F : ℕ} (h : bandCheck fuel lo hi A F = true) :
    TailBand lo hi A F := by
  have hp : 0 < period A 0 := by unfold period; positivity
  have hcover := cover_good _ (banks_sound lo hi A F 0 (F+1)) h
  intro x _ _
  exact all_real hp hcover x

end HeptagonalAnnulus.Sweep

namespace HeptagonalAnnulus.Sweep

abbrev Lookup := ℕ → Option Row
abbrev Tape := List ℕ

def choice (lookup : Lookup) (b : ℕ) (x stop : ℤ) : Bool × ℤ :=
  if b=255 then (false,stop) else
  match lookup (b%128) with
  | none => (true,x)
  | some s =>
    if b<128 then (true,tip s x) else (false,min stop (nextStart s x))

theorem choice_good {W P look} (h : ∀ i s, look i = some s → SoundRow W P s)
    (b x stop) (hc : (choice look b x stop).1=true) :
    Good W P x (choice look b x stop).2 := by
  by_cases hb : b=255
  · simp [choice,hb] at hc
  cases hs : look (b%128) with
  | none => simpa [choice,hb,hs] using (good_empty (W:=W) (P:=P) (l:=x) le_rfl)
  | some s =>
    by_cases hb' : b<128
    · simp only [choice,hb,if_false,hs,hb',if_true]
      intro z hz hz' j
      have hgood := reach_good (W:=W) (P:=P) (x:=x) (ss:=[s])
        (by intro s' hs'; simp only [List.mem_singleton] at hs'; subst s'; exact h _ _ hs)
      exact hgood z hz (lt_of_lt_of_le hz' (by exact_mod_cast (le_max_left (tip s x) (reach x [])))) j
    · simp [choice,hb,hs,hb'] at hc

def codedScan (look : Lookup) : ℕ → ℤ → ℤ → Tape → Option (List Hole × Tape)
  | 0, x, stop, tape => if stop ≤ x then some ([],tape) else none
  | n+1, x, stop, tape =>
    if stop ≤ x then some ([],tape) else
    match tape with
    | [] => none
    | code::rest =>
      let act := choice look code x stop
      if x < act.2 then
        (codedScan look n act.2 stop rest).map fun (holes,more) =>
          (if act.1 then holes else (x,act.2)::holes,more)
      else none

theorem codedScan_good {W P look} (h : ∀ i s, look i=some s → SoundRow W P s)
    (n) {x stop tape gaps more} (hc : codedScan look n x stop tape = some (gaps,more))
    (hg : ∀ z∈gaps, Good W P z.1 z.2) : Good W P x stop := by
  induction n generalizing x tape gaps more with
  | zero =>
    by_cases he : stop ≤ x
    · exact good_empty he
    · simp [codedScan,he] at hc
  | succ n ih =>
    by_cases he : stop ≤ x
    · exact good_empty he
    cases tape with
    | nil => simp [codedScan,he] at hc
    | cons b tail =>
      let act := choice look b x stop
      by_cases hp : x<act.2
      · change x < (choice look b x stop).2 at hp
        simp only [codedScan,he,if_false,hp,if_true] at hc
        cases hn : codedScan look n act.2 stop tail with
        | none => simp [act] at hn; simp [hn] at hc
        | some out =>
          obtain ⟨holes,rest⟩ := out
          change codedScan look n (choice look b x stop).2 stop tail = _ at hn
          simp only [hn,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hc
          obtain ⟨hlist,_⟩ := hc
          intro y hxy hys j
          cases ha : act.1 with
          | false =>
            change (choice look b x stop).1 = false at ha
            simp only [ha,Bool.false_eq_true,if_false] at hlist
            subst gaps
            by_cases hcut : y < (act.2:ℝ)
            · exact hg (x,act.2) (by simp [act]) y hxy hcut j
            · exact ih hn (fun z hz => hg z (by simp [hz])) y (le_of_not_gt hcut) hys j
          | true =>
            change (choice look b x stop).1 = true at ha
            simp only [ha,if_true] at hlist
            subst gaps
            by_cases hcut : y < (act.2:ℝ)
            · exact choice_good h b x stop ha y hxy hcut j
            · exact ih hn hg y (le_of_not_gt hcut) hys j
      · have hn : ¬x < (choice look b x stop).2 := hp
        simp [codedScan,he,hn] at hc

def traverse {α : Type} (run : α → Tape → Option Tape) : List α → Tape → Option Tape
  | [], tape => some tape
  | x::xs, tape => (run x tape).bind (traverse run xs)

theorem traverse_mem {α : Type} {run : α → Tape → Option Tape} {xs : List α} {input output}
    (h : traverse run xs input = some output) {z} (hz : z∈xs) :
    ∃ a b, run z a = some b := by
  induction xs generalizing input with
  | nil => simp at hz
  | cons x xs ih =>
    simp only [traverse] at h
    cases hn : run x input with
    | none => simp [hn] at h
    | some next =>
      simp only [hn,Option.bind_some] at h
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨_,_,hn⟩
      · exact ih h hz

def children (P : ℤ) (holes : List Hole) : List Hole :=
  holes.flatMap fun z => (List.range 5).map fun (j : ℕ) => (z.1+(j:ℤ)*P,z.2+(j:ℤ)*P)

theorem lift_hole {W P holes z} (hz : z∈holes)
    (h : ∀ c ∈ children P holes, Good W (5*P) c.1 c.2) : Good W P z.1 z.2 := by
  intro x hxl hxr m
  let j := (m%5).toNat
  have hj : (j:ℤ) = m%5 := by dsimp [j]; omega
  have hj5 : j<5 := by omega
  have decomp : m = (j:ℤ)+5*(m/5) := by omega
  have hmem : (z.1+(j:ℤ)*P,z.2+(j:ℤ)*P) ∈ children P holes :=
    List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr hj5,rfl⟩⟩
  have hh := h _ hmem (x+((j:ℤ)*P:ℤ))
    (by change ((z.1+(j:ℤ)*P:ℤ):ℝ) ≤ _; push_cast; linarith)
    (by change _ < ((z.2+(j:ℤ)*P:ℤ):ℝ); push_cast; linarith) (m/5)
  convert hh using 1
  push_cast
  have hm : (m:ℝ) = (j:ℝ)+5*(↑(m/5):ℝ) := by exact_mod_cast decomp
  rw [hm]
  ring

def codedCover (fuel : ℕ) : List Lookup → ℤ → Hole → Tape → Option Tape
  | [], _, z, tape => if z.2≤z.1 then some tape else none
  | look::rest, P, z, tape =>
    (codedScan look fuel z.1 z.2 tape).bind fun (holes,more) =>
      traverse (codedCover fuel rest (5*P)) (children P holes) more

def SoundLookups (W : ℝ → Prop) : ℤ → List Lookup → Prop
  | _, [] => True
  | P, look::rest => (∀ i s, look i=some s → SoundRow W P s) ∧ SoundLookups W (5*P) rest

theorem codedCover_good {W fuel} (looks : List Lookup) {P z tape more}
    (hs : SoundLookups W P looks) (hc : codedCover fuel looks P z tape = some more) :
    Good W P z.1 z.2 := by
  induction looks generalizing P z tape more with
  | nil =>
    by_cases h : z.2≤z.1
    · exact good_empty h
    · simp [codedCover,h] at hc
  | cons look rest ih =>
    simp only [codedCover] at hc
    cases hscan : codedScan look fuel z.1 z.2 tape with
    | none => simp [hscan] at hc
    | some out =>
      obtain ⟨holes,left⟩ := out
      simp only [hscan,Option.bind_some] at hc
      apply codedScan_good hs.1 fuel hscan
      intro u hu
      apply lift_hole (W:=W) (P:=P) hu
      intro child hchild
      obtain ⟨i,o,ho⟩ := traverse_mem hc hchild
      exact ih hs.2 ho

def lookup (lo hi A F f i : ℕ) : Option Row :=
  (pieces lo hi A F f (i/2))[i%2]?

def lookups (lo hi A F : ℕ) : ℕ → ℕ → List Lookup
  | _, 0 => []
  | f, n+1 => lookup lo hi A F f :: lookups lo hi A F (f+1) n

private theorem lookups_sound (lo hi A F f count : ℕ) :
    SoundLookups (TailArc lo hi A F) (period A f) (lookups lo hi A F f count) := by
  induction count generalizing f with
  | zero => trivial
  | succ n ih =>
    constructor
    · intro i s hs
      change (pieces lo hi A F f (i/2))[i%2]? = some s at hs
      exact pieces_sound (List.mem_of_getElem? hs)
    · have h : 5*period A f = period A (f+1) := by unfold period; push_cast; rw [pow_succ]; ring
      rw [h]
      exact ih (f+1)

def tapeCheck (fuel lo hi A F : ℕ) (tape : Tape) : Bool :=
  (codedCover fuel (lookups lo hi A F 0 (F+1)) (period A 0) (0,period A 0) tape).isSome

theorem tapeCheck_sound {fuel lo hi A F tape} (h : tapeCheck fuel lo hi A F tape=true) :
    TailBand lo hi A F := by
  obtain ⟨more,hm⟩ := Option.isSome_iff_exists.mp h
  have hcover := codedCover_good _ (lookups_sound lo hi A F 0 (F+1)) hm
  have hp : 0 < period A 0 := by unfold period; positivity
  intro x _ _
  exact all_real hp hcover x

def bytes : ℕ → ℕ → Tape
  | 0, _ => []
  | n+1, packed => (packed%256)::bytes n (packed/256)

end HeptagonalAnnulus.Sweep

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand000 : SeedCover 200000000000 201041666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 248
      0x464848474242424242ff4042424242424242424246c641c148484742423e38393a3434343434ff3a343434343238b8393a3434343434ff373aff3aba3e3a3434343434ff393a343434343236b63a38393a3434343434ff3aff3bb93eff424242423e424245c142c242424242424242424242ff40c048484642424042424242404242ff41c1424242424242423e3a3434343434ff3a38393a3434343434ff373a343432343438b839ff3aba3e3a343434323436b63a3a3434343434ff393a3434343434ff3a3839ff3bb93eff4242ff43c14448484842424242424242424242ff40c0474242424242ff464848474cc748c847c746c649c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand001 : SeedCover 201041666666 202083333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 250
      0x464848474242424242ff404242424242424242424642c241c148484742423e38393a3434343434ff3a343434343238b8393a3434343434ff373aff3aba3e3a3434343434ff393a343434343236b63a38393a3434343434ff3aff3bb93eff424242423e424245c142c242424242424242424242ff40c048484642424042424242404242ff41c1424242424242423e3a3434343434ff3a38393a3434343434ff373a343432343438b839ff3aba3e3a343434323436b63a3a3434343434ff393a3434343434ff3a3839ff3bb93eff4242ff43c14448484842424242424242424242ff40c043474242424242ff464848474cc748c847c746c649c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand002 : SeedCover 202083333333 203125000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 218
      0x464848474242424242ff404242424242424242424642c241c14848474242424242424242424242423e343434343238b8393a3434343434ff373a3aba3e3a3434343434ff393a343434343236b63aff3b3eff42424242404242ff40c045c142c24242424242ff4848464242404242ff424242424242423e3a3434343434ff373a343432343438b8393aba3e3a343434323436b63a3a3434343434ff39ff3b3eff424242424042424242404242ff43c144c441c148484842424242424242424242ff40c043474242424242ff464848474cc748c847c746c649c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand003 : SeedCover 203125000000 204166666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 236
      0x464848474242424242ff4042424242424242424242424242424642c241c140c04848474242424242424242424242423e34343434323834b4393a3434343434ff373a3aba3e3a3434343434ff35393a343434343236b63aff3b3eff42424242404242ff40c045c142c24242424242ff4848464242404242ff424242424242423e3a3434343434ff373a34343234343834b4393aba3e3a343434323436b63a3a3434343434ff3539ff3b3eff424242424042424242404242ff43c144c441c1484848424240424242424242424242424242ff41c140c043474242424242ff464848474cc748c847c746c649c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand004 : SeedCover 204166666666 205208333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 236
      0x464848474242424242ff4042424242424242424242424242424642c241c140c04848474242424242424242424242423e34343434323834b4393a3434343434ff373a3aba3e3a3434343434ff35393a343434343436b63aff3b3eff42424242404242ff40c045c142c24242424242ff4848464242404242ff424242424242423e3a3434343434ff373a34343234343834b4393aba3e3a343434343436b63a3a3434343434ff3539ff3b3eff424242424042424242404242ff43c144c441c1484848424240424242424242424242424242ff41c140c043474242424242ff464848474cc748c847c746c649c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand005 : SeedCover 205208333333 206250000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 236
      0x464848474242424242ff4042424242424242424242424242424642c241c140c04848474242424242424242424242423e34343434323834b4393a3434343434ff373a3aba3e3a3434343434ff35393a343434343436b63aff3b3eff42424242404242ff40c045c142c24242424242ff4848464242404242ff424242424242423e3a3434343434ff373a34343234343834b4393aba3e3a343434343436b63a3a3434343434ff3539ff3b3eff424242424042424242404242ff43c144c441c1484848424240424242424242424242424242ff41c140c043474242424242ff464848474cc748c847c746c649c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand006 : SeedCover 206250000000 207291666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 274
      0x3234343434ff393a3434343434ff373aff3e3a393a3434343434ff3aff3b3e3eff4242424240424242424242424242424242424246c642c241c140c04848474242424242424242424242423e34343434323834b4393a3434343434ff373a3aba3e3a3434343434ff35393a343434343436b63aff3b3eff42424242404242ff40c045c142c2424242424242423e3a3434343434ff373a34343234343834b4393aba3e3a343434343436b63a3a3434343434ff3539ff3b3eff424242424042424242404242ff43c144c441c1484848424240424242424242424242424242424242423e3e3a3434343434ff3a38393aba3e3a343432343436b63a3a3434343434ffffffff41c140c043c1474c48c84746c6494c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand007 : SeedCover 207291666666 208333333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 486
      0x3234343434ff393a3434343434ff3aff3e3a393a3434343434ff3aff3e3eff4242424240424242424242424242424242424246c642c241c140c04848474242424242424242424242423e34343434302628262727ff2c2c2c2628282627ffff2c242826272218191a1718ff1e1e181eff222222ffff2826272628ff2a2cff3030ff343434343238b834b4393a3434343434ff3aff3e3a343434343434342627262828ff2022191a171818ff1e1b1e1cff2222ff26282627ff2c2c2cff2c2c2622282627ff2828262726ff2aff303030ff3434ff35b3393a3434343434ff3aff3eff42424242404242ff40c045c142c2424242424242423e3a3434343434ff3a34343030302c2726282826ff2628262727ff2c2cff2a2c2c2428262722221e1e181e191a171818ffff2222ffff2826272628ffffff3434343432343438b834b439ff3e3a3434343434ff3a3a343434343430302c2c2627262828ff2220221e1b1e1c1a17181819ffff22ff26282627ff2cff2628282627ff2a2c2c2622282627ffff30ff34343434ff35b339ff3eff424242424042424242404242ff43c144c441c1484848424240424242424242424242424242424242423e3e3a3434343434ff3a3839ff3e3a3434323434ff3a3a3434343434ffffffff41c140c043c1474c48c84647c7494c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand008 : SeedCover 208333333333 209375000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 814
      0x3234343434ff393a3434343434ff3aff3e3a34343430302c2c2c2726282826ff2628262720221c2222ffffff2222222218191a1718ff1e1e1a0e0d080b0a0c0aff10100e8e12141414ff1a1819ff1effff24282627ff2828262726ff2a2c2cff30ff34ff393a3434343434ff3aff3e3eff4242424242424242424242424242424242424246c642c241c140c04848474242424242424242424242423e3434343430262826271e1c171818191aff1e1a14080b0c0c0aff0c101010ff0f141414ff181619ffff22222022ffff2c2c2c2628282627ffff2c242826272218191a1718ff1e1e181e1d9d222222ffff2826272628ff2a2cff3030ff343434343238b834b4393a3434343434ff3aff3e3a343434343434342627262828ff2022191a171818ff1e1b1e1cff1c2222ff26282627ff2c2c2cff2c2c2222221e18191a0d0a0c0a080bff10100e0e8e12141414ff1aff1e1818191a17ff1eff22ff24282627ff2828262726ff2aff303030ff3434ff35b3393a3434343434ff3aff3eff42424242404242ff40c045c142c24242424242ff4848474242404242ff424242424242423e3a3434343434ff3a34343030302c2726282826ff26282627221c171818191aff1e1a141414141010100a080b0c0cff0cff0fff181619ff1eff222220ffff2c2cff2a2c2c2428262722221e1e181e191a171818ff1d9d2222ffff2826272628ffffff3434343432343438b834b439ff3e3a3434343434ff3a3a343434343430302c2c2627262828ff2220221e1b1e1c1a17181819ffff1c22ff26282627ff2cff2628282627ff2a2c2c2222222218191a14141410100e0d0b0a0c0a08ff0e8e12ff1aff1e1818191a17ff1e1effff24282627ffff30ff34343434ff35b339ff3eff424242424242424242424242ff43c144c441c1484848424242424242424242424242424242424242423e3e3a3434343434ff3a34302c2c2c2726282826ff262826271e16191a1414141410100b0c0c0a08ff0c10ff0fff18ff1e1c1a17181819ffff22222022ffffff22221d2222ff24282627ff2828262726ff2a2c2cff3030ff34343438b839ff3e3a3434323434ff3a3a3434343434ffffffff41c140c043c1474c48c846c647c7494c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand009 : SeedCover 209375000000 210416666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 700
      0x3234343635ff383a3635363434ff3aff3e3a34353630302c2c2c2726282826ff2628282720221e1c171818191aff1e1bff2222ffffff2222222218191a1718ff1e1e181effff24282627ff2828262726ff2a2c2cff30ff3435b33a3434363536ff3aff3e3eff4242424242424242424242424242424242424246c642c241c140c04848474242424242424242424242423e3434363530262828271e1c171818191aff1e1bff22222022ffff2c2c2c2628282627ffff2c242826272218191a1718ff1e1e181eff222222ffff2826272628ff2a2cff3030ff3434363532ff34b4383a3536343436ff3aff3e3a353635343435362627262828ff2022191a171818ff1e1b1e1cff2222ff26282827ff2c2c2cff2c2c2222221e181e1818191a17ff1eff22ff24282627ff2828262726ff2aff303030ff3434ff35b33a3436353634ff3aff3eff42424242404242ff40c045c142c24242424242ff4848474242404242ff424242424242423e3a3634343635ff3a36353030302c2726282826ff26282827221c171818191aff1e1b1eff222220ffff2c2cff2a2c2c2428262722221e1e181e191a171818ffff2222ffff2826272628ffffff34343635323434ff34b438ff3e3a3635363434ff3a3a353434353630302c2c2627262828ff2220221e1b1e1c1a17181819ffff22ff26282827ff2cff2628282627ff2a2c2c22222222181e1818191a17ff1e1effff24282627ffff30ff34343536ff35b3ff3eff424242424242424242424242ff43c144c441c1484848424242424242424242424242424242424242423e3e3a3434363536ff3a35302c2c2c2726282826ff262828271e1b1e1c1a17181819ffff22222022ffffff2222181e1818191a17ff1e1eff2222ff24282627ff2828262726ff2a2c2cff3030ff343436ff3438ff3e3a3536323436ff3a3a3434353635ffffffff41c140c043c1474c48c846c647c7494c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand010 : SeedCover 210416666666 211458333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 284
      0x3234343635ff383a3635363434ff3aff3e3a3435363534ff353a3434363536ff3aff3e3eff4242424242424242424242424242424242424246c642c241c140c04848474242424242424242424242423e343436353234b4383a3536343436ff3aff3e3a3536353434ff353a3436353634ff3aff3eff42424242404242ff40c045c142c24242424242ff4848474242404242ff424242424242423e3a3634343635ff3a363532343434b438ff3e3a3635363434ff3a3a3534343536ff35ff3eff424242424242424242424242ff43c144c441c1484848424242424242424242424242424242424242423e3e3a3434363536ff3a353034343634b438ff3e3a3536343436ff3a3a3434353635ffffffff41c140c043c1474cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand011 : SeedCover 211458333333 212500000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 360
      0x32343030302c262826272526ff2c2cff3034b43635ff383a3635363434ff3aff3e3a3435363534ff3a3434363536ff3aff3e3eff4242424242424242424242424242424242424246c642c241c140c0484847424242424242423e34302c2c2c262826272526ffff30303034b4363532ff383a3536343436ff3aff3e3a302e2a2c2c2526282627ff29ff3030ff3536353434ff3a3436353634ff3aff3eff42424242404242ff45c142c24242424242ff4848474242404242ff424242424242423e3a3634343635ff3a363532343030262628262725ff2c2c2cff303034b4ff38ff3e3a3635363434ff3a3a35343430302e2725262826ff292a2c2cff30ff3536ffff3eff42424242424242ff43c144c4484848424242424242424242424242424242424242423e3e3a3434363536ff3a3532343436ff38ff3e3a3536343436ff3a3a34342e2c2c2725262826ff292aff303030ff353635ffffffff41c140c043c1474cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand012 : SeedCover 212500000000 213541666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 786
      0x32343030302c26282827161818191aff1e1b1e1cff1c22222022ffff2826272526ff2c2c2c26282827161818191aff1e1b1e1cff22222022ffff262826272526ff2c2cff2bab30ff3635ff383a3635363434ff3aff3e3a343030302e2c2526282627ff24282627222222221e1e1a1e1a16181819ffffff29a72a2c2c2526282627ff24282627222222221e1e1a1e1a161a1819ff1d9dffff2a2cff2aaaff363534ff3a3434363536ff3aff3e3eff424242424242424242ff42c2484846424242424242423e34302c2c2c26282827222220221e1c1a16181819ff1e1bff1cffff2826272526ff2c2c2c26282827222220221e1c1a16181819ff1e1bffffff262826272526ffff2bab303030ff363532ff383a3536343436ff3aff3e3a302e2a2c2c2526282627ff242826272222221a1e18191a1618ff1e1eff22ff29a72a2c2c2526282627ff242826272222221a1e18191a161aff1e1e1d9d22ffffff2aaa3030ff36353434ff3a3436353634ff3aff3eff42424242404242ff45c342c24242424242ff4848464242424242ff424242424242423e3a3634343635ff3a363532343030221e1c1a16181819ff1e1bff1c222220ff26282827ff2628262725ff2c2c2c221e1c1a16181819ff1e1bff222220ff26282827ff262628262725ff2c2c2cff2bab3030ffff38ff3e3a3635363434ff3a3a35343430302e2725262826ff1a1e18191a1618ff1e1eff22222222ff2428262729a72a2c2c2725262826ff1a1e18191a161aff1e1e1d9d22222222ff24282627ff2a2c2cff2aaa30ff36ffff3eff42424242424242ff43c344c44848484242424242424242423e3e3a3434363536ff3a3532342c2c18191a1618ff1e1b1e1cff1c22222022ff26282827ff2628262725ff2c2c2c18191a1618ff1e1b1e1cff22222022ff26282827ff262628262725ff2cff2bab30303030ff36ff38ff3e3a3536343436ff3a3a34342e2c2c2725262826ff222222221e1e1a1e1818191a16ffffff2428262729a72a2c2c2725262826ff222222221e1e1a1e1a18191a16ff1d9dff24282627ff2aff2aaa303030ff3635ffffffff43c34cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand013 : SeedCover 213541666666 214583333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 754
      0x32343030302c26282827161818191aff1e1b1e1c1c9c22222022ffff2826272526ff2c2cff2b30ff3635ff383a3635363434ff3aff3e3a343030302e2c2526282627ff24282627222222221e1e1a1e1a161a1819ffff1dffff2a2c2aaaff363534ff3a3434363536ff3aff3e3eff42434244423536343436ff3a3a34342e2c2826272526ff262722221e1a1e191a161a18ff1eff1d2222ff2428ff2a2c2aaa303030ff3635ff3aff3e3e3a3532342c28272220221b1e1c161818191aff1e1c9c22ff2628ff2725262826ff2c2cff2b30303030ff36ff383a3436353634ffff3e4241bd40434244ff42c2484846424444424342443e34302c2c2c26282827222220221e1c1a16181819ff1e1b1c9cffff2826272526ffff2b303030ff363532ff383a3536343436ff3aff3e3a302e2a2c2c2526282627ff242826272222221a1e18191a161aff1e1eff1d22ffff2aaa3030ff36353434ff3a3436353634ff3aff3eff42434244404243ff45c342c24240434244ff4848484244424143ff424343424442433e3a3634343635ff3a363532343030221e1c1a16181819ff1e1b1c9c222220ff26282827ff2628262725ff2c2c2cff2b3030ffff38ff3e3a3635363434ff3a3a35343430302e2725262826ff1a1e18191a161aff1e1eff1d22222222ff24282627ff2a2c2c2aaa30ff36ffff3eff42444243424444ff43c344c44848484244423e3634343635ff3a3a343030302e2c2c2826272526ff2627221e1a18191a16ff1e1e1aff1d222222ff2428ff2a2aaaff363534ff3aff3e3e3a32343030302c2c282720221c191a161818ff1e1b1e1c9c2222ff2628ff2725262826ff2cff2b30ff3635ff383a3635363434ffff41bd404343424442433e3e3a3434363536ff3a3532342c2c18191a1618ff1e1b1e1c1c9c22222022ff26282827ff2628262725ff2cff2b30303030ff36ff38ff3e3a3536343436ff3a3a34342e2c2c2725262826ff222222221e1e1a1e1a18191a16ffff1dff24282627ff2a2aaa303030ff3635ffffffff43c34cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand014 : SeedCover 214583333333 215625000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 492
      0x32343030302c262826272526ff2c2cff30ff3635ff383a3635363434ff3aff3e3a363030302e2c2526282627ff292a2cffff363534ff3a3434363536ff3aff3e3eff42434244423536343436ff3a3a34362e2c2826272526ff292a2cff303030ff3635ff3aff3e3e3a3532342c262725262826ff2c2cff30303030ff36ff383a3436353634ffff3e4241bd40434244ff42c2484846424444424342443e34302c2c2c262826272526ffff303030ff363532ff383a3536343436ff3aff3e3a302e2a2c2c2526282627ff29ff3030ff36353436ff3a3436353634ff3aff3eff4243424440424143ff45c342c24240434244ff4848484244424143ff42404343424442433e3a3634343635ff3a363532343030262628262725ff2c2c2cff3030ffff38ff3e3a3635363434ff3a3a35343630302e2725262826ff292a2c2cff30ff36ffff3eff42444243424444ff43c344c44848484244423e3634343635ff3a3a363030302e2c2c2826272526ff292affff363534ff3aff3e3e3a32343030302c2c262725262826ff2cff30ff3635ff383a3635363434ffff41bd404343424442433e3e3a3434363536ff3a3532342c2c262628262725ff2cff30303030ff36ff38ff3e3a3536343436ff3a3a34362e2c2c2725262826ff292aff303030ff3635ffffffff43c34cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand015 : SeedCover 215625000000 216666666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 222
      0x422e2c2c2628262725ff292aff303030ff36353436ff363a3a3434323635ff3aff3e3e3e3e42c2414043424442c248484642444442434244403e3635343630302e2a2c2c2628262725ff29ff30ffff363a3a3432363534ff3aff3e3e3e42c243ff4542c24240434244ff4848484244424143ff423c3e3e3a3534343336ff383a30262526282627ff2c2c2cff303030ff3635323437b5ff3eff434342444243424444ff4344c44848484244423e3c3e3e3a3434333635ff383a363532343030302c262526282627ff2c2cff30ff37b5ff4140c04343ff434cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand016 : SeedCover 216666666666 217708333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 426
      0x422e2c2c2628262725ff292aff303030ff36353436ff3a3a3434333635ff3a2e2c2c2628262725ff292a2c2c2628262725ff292aff2aaa303030ff36353436ff363a3a3434323635ff3aff39b93e3e3e3e42c24140434244ff48484642444442434244403e3635343630302e2a2c2c2628262725ff29ff30ffff3a3a3433363534ff3a3635343630302e2a2c2c2628262725ff292a2c2c2628262725ff29ff2aaa30ffff363a3a3432363534ff3aff39b93e3e3e42c243ff45c3423c3e3e3a3534343336ff383a37ff3e40c0434244ff4848484244423e363a3a3432363534ff3aff3e3e3eff4143ff423c3e3e3a3534343336ff383a30282526282627ff2c2c2c282526282627ff2c2c2cff2bab303030ff3635323437b53a3534343336ff383a30282526282627ff2c2c2cff303030ff36353234ffff38b83eff434342444243424444ff44c44848484244423e3c3e3e3a3434333635ff383a363532343030302c282526282627ff2c2c2c282526282627ff2c2cff2bab30ff37b53a3434333635ff383a363532343030302c282526282627ff2c2cff30ffffff38b84140c04343ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand017 : SeedCover 217708333333 218750000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 378
      0x422e2c2c2628262724ff292aff2a303030ff36353436ff3a3a3434333635ff3a2e2c2c2628262724ff292aff303030ff36353436ff363a3a3434323635ff3aff39b93e3e3e3eff4140434244ff48484642444442434244403e3635343630302e2a2c2c2628262724ff29ff2a30ffff3a3a3433363534ff3a3635343630302e2a2c2c2628262724ff29ff30ffff363a3a3432363534ff3aff39b93e3e3eff43ff45c3423c3e3e3a3534343336ff383a37ff3e40c0434244ff4848484244423e363a3a3432363534ff3aff3e3e3eff4143ff423c3e3e3a3534343336ff383a30282426282627ff2c2c2cff303030ff3635323437b53a3534343336ff383a30282426282827ff2c2c2c2bab303030ff36353234ffff38b83eff4342444243424444ff44c44848484244423e3c3e3e3a3434333635ff383a363532343030302c282426282627ff2c2cff30ff37b53a3434333635ff383a363532343030302c282426282827ff2c2c2bab30ffffff38b84140c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand018 : SeedCover 218750000000 219791666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 294
      0x422e2c2c2628262724ff292a2aaa303030ff36353436ff3a3a3434333635ff3a363a3a3434323635ff3aff39b93e3e3e3eff4140434244ff48484642444442434244403e3635343630302e2a2c2c2628262724ff292aaa30ffff3a3a3433363534ff3a363a3a3433363534ff3aff39b93e3e3eff43ff45c3423c3e3e3a3534343336ff383a37ff3e40c0434244ff4848484244423e363a3a3432363534ff3aff3e3e3eff4143ff423c3e3e3a3534343336ff383a373a3534343336ff383a30282426282827ff2c2c2cff2b303030ff36353234ffff38b83eff4344444243424444ff44c44848484444423e3c3e3e3a3434333635ff383a373a3434333635ff383a363532343030302c282426282827ff2c2cff2b30ffffff38b84140c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand019 : SeedCover 219791666666 220833333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1002
      0x42343a3a3434333635ff3a302c2c2628282725ff282627221e1e191a141410100d090b0c0c0aff10ff1414ff1a18ff1e18191a171affff222222ff26ff2cff303030ff3635343636b63a3a34362e2c2826271e1e1a14140d090b0c0c0aff101010ff1414ff1a1819ff1e191a171a18ffff22222222ff26ff262a2cff30303032b23635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343630302e2a2c2c262826272222221a18191a141414140c0a090b0cff1010100dffffff1e171a18191aff1e1eff22ffff2826271a18191a17ff1e141818191aff1e1eff22222222ff2826a6ff30ffff3a3a3430303026282827221e18191a1618ff1e1e1a171a1819ffff222222ffff2828272220221a191a14141010100c0c0a080b0d8b0cff1414ff18ff1e1c1a14181819ff1eff22ff26ff2c2c2cff30ff363534ff3aff3e3e3e42c2434244403e343a3a3433363534ff3a363a3a3433363534ff3aff39b93e3e3eff43ff45c3423c3e3e3a3534342c2727191a14140c1010100a080b0c0cffff1414ff181aff1e1c161818191aff1eff22222022ff262828ff2c2cff30303030ff3336ff383a3027222220221e1c1818191a16ff1e141410100a080b0c0cff0c10ff1414ff181a191affffff262828ff2226282627ff2c2c2cff303030ff36353634ff37ff3e40c0434244ff4848484244423e363534363030302c2c2c2628282725ff2826271a18191a1414100d0c0c0a090bff1010ff1414ffff1e171a18191aff1e1eff22222222ff26ffff30ff36b63a3a363030302e2c2c282627222222221e1a18191a17ff1e1e191a14140c0c0a090bff1010100dff1414ff1a18ffffff26ff262aff32b2363534ff3aff3e3e3eff4143ff423c3e3e3a3534343336ff383a373a3534343336ff383a37ff38b83eff434444423e3e3e3a3534362e2a2c2c27221e18191a171aff1e1e1a14140d0a090b0c0cff0a101010ff1414ff1a1819ffff222222ff262826ff22222218191a1418ff1e1e1a171a1819ff1eff22ff28282627ffff303030ff36ff3a3a3027222222221e1e1a18191a17ff1e161818191affffff262828ff27221e1c1818191a16ff1e0c1010100c0a080b0cffff14141414ff181a191affff222220ff26282827ff2c2c2cff303030ff36353434ffff3eff43424444ff44c44848484444423e3c3e3e3a34343030302c2c272722222022191a161818ff1e1a191a14141010100b0c0c0a08ff0cff1414ff18ff1e1cffff262828ff2cff30ff333635ff383a363536343030302c272220221a16181819ff1e191a1414100b0c0c0a08ff0c1010ff1414ff181aff1e1cff22ff262828ff2226282627ff2c2cff30ffff373a3434333635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup00 : SeedCover 200000000000 220833333333 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand000 certifiedBand001) (SeedCover.join certifiedBand002 (SeedCover.join certifiedBand003 certifiedBand004))) (SeedCover.join (SeedCover.join certifiedBand005 certifiedBand006) (SeedCover.join certifiedBand007 (SeedCover.join certifiedBand008 certifiedBand009)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand010 certifiedBand011) (SeedCover.join certifiedBand012 (SeedCover.join certifiedBand013 certifiedBand014))) (SeedCover.join (SeedCover.join certifiedBand015 certifiedBand016) (SeedCover.join certifiedBand017 (SeedCover.join certifiedBand018 certifiedBand019)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand020 : SeedCover 220833333333 221875000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1126
      0x42363a3a3434333635ff3a302c2c2628282725ff282627221e1e191a141410100d090b0c0c0aff0a10ff1414ff1a18ff1e18191a171aff1d9d222222ff26ff2cff303030ff3635343636b6353a3a34362e2c2826271e1e1a14140d090b0c0c0aff101010ff1414ff1a1819ff1e191a171a18ffff22222222ff26ff262722221e1a171a1819ff1e191a141818ff1eff2222ff282826a62a2cff30303032b23635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343630302e2a2c2c262826272222221a18191a141414140c0a090b0cff0a1010100dffffff1e171a18191aff1e1eff22ffff2826271a18191a17ff1e161a18191aff1e1eff22222222ff2826a6ff3032b2ff3a3a3430303026282827221e18191a161a1b991e1e1a171a1819ffff222222ffff2828272220221a191a14141010100c0c0a080b0d8b0cff1414ff18ff1e1c1a161a1819ff1eff2225a126ff2c2c2cff30ff363534ff3aff3e3e3e42c2434244403e363a3a3433363534ff3a363a3a3433363534ff3aff39b93e3e3eff43ff45c3423c3e3e3a3534342c2827222222191a161a18ff1e1e171a18191aff1eff22ff2628ff2727191a14140c1010100a080b0c0cffff1414ff181aff1e1c161a18191aff1eff22222022ff262828ff2c2cff30303030ff3336ff383a3027222220221e1c1a18191a16ff1e141410100a080b0c0c0d8b0c10ff1414ff181a191affff1cff262828ff2426282627ff2c2c2cff303030ff3635363434b437ff3e40c0434444ff4848484244423e363534363030302c2c2c2628282725ff2826271a18191a1414100d0c0c0a090bff0a1010ff1414ffff1e171a18191aff1e1e1d9d22222222ff26ffff30ff36b6353a3a363030302e2c2c282627222222221e1a18191a17ff1e1e191a14140c0c0a090bff1010100dff1414ff1a18ffffff26ff2627221e1818191a14ff1e1e191a171a18ffff222222ff282826a62aff32b2363534ff3aff3e3e3eff4143ff423c3e3e3a3534343336ff383a373a3534343336ff383a37ff38b83eff434444423e3e3e3a3534362e2a2c2c27221e18191a171aff1e1e1a14140d0a090b0c0cff0c101010ff1414ff1a1819ffff222222ff22262826ff22222218191a161aff1e1e1a171a1819ff181eff22ff28282627ffff303030ff36ff3a3a3027222222221e1e1a18191a17ff1e161a18191affffff262828ff27221e1c1a18191a16ff1e0c1010100c0a080b0c0d8bff14141414ff181a191affff222220ff26282827ff2c2c2cff303030ff3336353434ffff3eff43424444ff44c44848484444423e3c3e3e3a34343030302c2c282722221e191a171a18ff1e18191a161aff1eff2222ff2628ff272722222022191a161a18ff1e1a191a14141010100b0c0c0a08ff0cff1414ff18ff1e1cffff262828ff2cff30ff333635ff383a363536343030302c272220221a161a1819ff1e191a1414100b0c0c0a080d8b0c1010ff1414ff181aff1e1cff1c22ff262828ff2426282627ff2c2cff30ff34b4373a3434333635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand021 : SeedCover 221875000000 222916666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1572
      0x42363a3a3434333635ff3a302c2c2628282725ff282627221e1e191a141410100d090b0c0c0aff10ff1414ff1a18ff1e18191a171aff1e1e191a141410100d090b0c0c0aff0c10ff1414ff1a18ff1e18191a171affff1d9d222222ff26ff2cff303030ff3635343636b6353a3a34362e2c2826271e1e1a14140d090b0c0c0aff101010ff1414ff1a1819ff1e191a171a18ff1e1e1a14140d090b0c0c0aff0a101010ff1414ff1a1819ff1e191a171a18ffff1d9d22222222ff26ff262722221e1a171a1819ff1e191a161a181b991eff2222ff282826a62a2cff30303032b23635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343633ff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2cff30ff363534ff3aff3e3e3e3e3635343630302e2a2c2c262826272222221a18191a141414140c0a090b0cff1010100dffffff1e171a18191aff1e1e1a18191a141414140c0a090b0cff0c1010100dffffff1e171a18191aff1e1eff1d9d22ff20ff2826271a18191a17ff1e161a18191a1b991e1eff22222222ff2826a6ff3032b2ff3a3a3430303026282827221e18191a161a1b991e1e1a171a1819ff18ff222222ffff2828272220221a191a14141010100c0c0a080b0d8b0cff1414ff18ff1e1c1a161a1819ff1eff1c2225a126ff2c2c2cff30ff363534ff3aff3e3e3e42c23cbc434244403e363a3a3433363534ff3a363a3a3433363534ff3aff39b93e3e3eff43ff45c3423c3e3e3a3534342c2827222222191a161a18ff1e1e171a18191aff181eff22ff2628ff2727191a14140c1010100a080b0c0c0d8bff1414ff181aff1e1c161a18191aff1e191a14140c1010100a080b0c0cffff1414ff181aff1e1c161a18191aff1eff1c9c22222222ff262828ff2c2cff30303030ff3336ff383a3027222222221e1c1a18191a16ff1e141410100a080b0c0c0d8b0c10ff1414ff181a191aff1e1c1a18191a16ff1e141410100a080b0c0cff0c10ff1414ff181a191affff1c9cff262828ff2426282627ff2c2c2cff303030ff3635363434b437ff3e40c0434444ff4848484244423e363534363030302c2c2c2628282725ff2826271a18191a1414100d0c0c0a090bff1010ff1414ffff1e171a18191aff1e1e1a18191a1414100d0c0c0a090bff0c1010ff1414ffff1e171a18191aff1e1eff1d9d22222222ff26ffff30ff36b6353a3a363030302e2c2c282627222222221e1a18191a17ff1e1e191a14140c0c0a090bff1010100dff1414ff1a18ff1e1a18191a17ff1e1e191a14140c0c0a090bff0a1010100dff1414ff1a18ffff1d9dff26ff2627221e1a18191a161b991e1e191a171a18ffff222222ff282826a62aff32b2363534ff3aff3e3e3eff4143ff423c3e3e3a3534343336ff383a373a3534343336ff383a37ff38b83eff434444423e3e3e3a3534362e2a2c2c27221e18191a171aff1e1e1a14140d0a090b0c0cff0c101010ff1414ff1a1819ff1d9d222222ff22262826ff22222218191a161a1b991e1e1a171a1819ff1a1eff22ff28282627ffff303030ff36ff3a3a3027222222221e1e1a18191a17ff181e161a18191affffff262828ff27221e1c1a18191a16ff1e0c1010100c0a080b0c0d8bff14141414ff181a191aff1e1c1a18191a16ff1e0c1010100c0a080b0cffff14141414ff181a191affff1c9c22222225a126282827ff2c2c2cff303030ff3336353434ffff3e3e3e3e3a3534362e2a2c2c2724262826ff22222218191a161aff1e1e1a1eff22ff28282627ffff303030ff36ff3a3a3336353434ffff3eff3dbd43424444ff44c44848484444423e3c3e3e3a34343030302c2c282722221e191a171a18ff181e18191a161aff1eff2222ff2628ff272722222222191a161a18ff1e1a191a14141010100b0c0c0a080d8b0cff1414ff18ff1e1c191a161a18ff1e1a191a14141010100b0c0c0a08ff0cff1414ff18ff1e1cff1c9cff262828ff2cff30ff333635ff383a363536343030302c272222221a161a1819ff1e191a1414100b0c0c0a080d8b0c1010ff1414ff181aff1e1c1a161a1819ff1e191a1414100b0c0c0a08ff0c1010ff1414ff181aff1e1cff1c9c22ff262828ff2426282627ff2c2cff30ff34b4373a3434333635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand022 : SeedCover 222916666666 223958333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1620
      0x42363a3a3434323635ff3a302c2c2628282725ff282627221e1e191a141410100d090b0c0c0aff10ff1414ff1a18ff1e18191a171aff1e1e191a141410100d0c10ff1414ff1a18ff1e18191a171affff1d9d222222ff222629a72cff303030ff3635343636b6353a3a34362e2c2826271e1e1a14140d090b0c0c0aff101010ff1414ff1a1819ff1e191a171a18ff1e1e1a14140d0c101010ff1414ff1a1819ff1e191a171a18ffff1d9d22222222ff2226ff262722221e1a171a1819ff181e191a161a181b991eff2222ff2828ff2a2cff30303033af3635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343632ff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2c26282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2cff2bab30ff36353437b53aff3e3e3e3e3635343630302e2a2c2c262826272222221a18191a141414140c0a090b0cff1010100dffffff1e171a18191aff1e1e1a18191a141414140c1010100dffffff1e171a18191aff1e1eff1d9d22ff22ff2826271a18191a17ff181e161a18191a1b991e1eff22222222ff28ffff3033afff3a3a3430303026282827221e18191a161a1b991e1e1a171a1819ff18ff222222ffff2828272222221a191a14141010100d0cff1414ff18ff1e1c1a161a1819ff1e1a191a14141010100c0c0a080bff0cff1414ff18ff1e1c1a161a1819ff1eff1c9c2225a126ff2c2c2cff30ff363534ff3aff3e3e3e42c23cbc434244403e363a3a3432363534ff3aff3e3e3eff43ff4245c3423c3e3e3a3534342c2827222222191a161a181b991e1e171a18191aff1a1eff22ff2628ff27191a14140c1010100dff1414ff181aff1e1c161a18191aff1e191a14140c1010100a080b0c0cffff1414ff181aff1e1e161a18191aff1eff1c9c2222222225a1262828ff2c2cff30303030ff3236ff383a3027222222221e1c1a18191a16ff1e141410100d0c10ff1414ff181a191aff1e1e1a18191a16ff1e141410100a080b0c0cff0c10ff1414ff181a191affff1c9c25a1262828ff262426282827ff2c2c2cff303030ff3635363434b437ff383e40c0434444ff4848484244423e363534363030302c2c2c2628282725ff2826271a18191a1414100d0c0c0a090bff1010ff1414ffff1e171a18191aff1e1e1a18191a1414100d0c1010ff1414ffff1e171a18191aff1e1eff1d9d22222222ff222629a7ff30ff36b6353a3a363030302e2c2c282627222222221e1a18191a17ff1e1e191a14140c0c0a090bff1010100dff1414ff1a18ff1e1a18191a17ff1e1e191a14140c1010100dff1414ff1a18ffff1d9dff2226ff2627221e1a18191a161b991e1e191a171a18ff18ff222222ff2828ff2aff33af363534ff3a39b93e3e3eff4143ff423c3e3e3a3534343236ff383a37ff3eff434444423e3e3e3a3534362e2a2c2c27221e18191a171aff1e1e1a14140d0a090b0c0cff101010ff1414ff1a1819ff1e18191a171aff1e1e1a14140d0c101010ff1414ff1a1819ffff1d9d222222ff24262826ff22222218191a161a1b991e1e1a171a1819ff1a1eff22ff28282627ffff303030ff36ff3a3a3027222222221e1e1a18191a17ff1a1e161a18191a1b99ffff262828ff221e1c1a18191a16ff1e0c1010100dff14141414ff181a191aff1e1e1a18191a16ff1e0c1010100c0a080b0cffff14141414ff181a191affff1c9c22222225a126282827ff2c2c2cff303030ff3036353434ffff3e3e3e3e3a353436302a2c2c2724262826ff22222218191a161aff1e1e1a1eff22ff28282627ff2a2c2c2724262828ff22222218191a161aff1e1e1a1eff22ff28282627ffff2aaa303030ff36ff343a3a3236353434ffff3eff3dbd43424444ff4443c34848484444423e3c3e3e3a34343030302c2c282722221e191a171a18ff1a1e18191a161a1b991eff2222ff2628ff2722222222191a161a18ff1e1a191a14141010100d0cff1414ff18ff1e1c191a161a18ff1e1a191a14141010100b0c0c0a08ff0cff1414ff18ff1e1eff1c9c25a1262828ff2cff30ff323635ff383a363536343030302c272222221a161a1819ff1e191a1414100d0c1010ff1414ff181aff1e1c1a161a1819ff1e191a1414100b0c0c0a08ff0c1010ff1414ff181aff1e1eff1c9c2225a1262828ff262426282827ff2c2cff30ff34b4373a3434323635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand023 : SeedCover 223958333333 225000000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1602
      0x42363a3a3436323635ff3a302c2c2628282725ff282627221e1e191a141410100d0a10ff1414ff1a18ff1e18191a171aff1e1e191a141410100d0c10ff1414ff1a18ff1e18191a171affff1d9d222222ff222629a72cff303030ff3635343636b6353a3a34362e2c2826271e1e1a14140d0a101010ff1414ff1a1819ff1e191a171a18ff1e1e1a14140d0c101010ff1414ff1a1819ff1e191a171a18ffff1d9d22222222ff2226ff262722221e1a171a1819ff181e191a161a181b991eff2222ff2828ff2a2cff30303033af3635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343632ff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2cff2b30ff36353437b53aff3e3e3e3e3635343630302e2a2c2c262826272222221a18191a141414140a1010100dffffff1e171a18191aff1e1e1a18191a141414140c1010100dffffff1e171a18191aff1e1eff1d9d22ff22ff2826271a18191a17ff181e161a18191a1b991e1eff22222222ff28ffff3033afff3a3a3430303026282827221e18191a161a1b991e1e1a171a1819ff18ff222222ffff2828272222221a191a14141010100d0cff1414ff18ff1e1c1a161a1819ff1e1a191a14141010100d0cff1414ff18ff1e1c1a161a1819ff1eff1c9c2225a126ff2c2c2c2bab30ff363534ff3aff3e3e3eff3cbc434244443e3635343630302e2a2c2c2628262722ff2826271a1e161a18191aff1e1eff22222222ff28ffff30ffff3a3a3430363534ff3aff3e3e3eff43ff42c245423c3e3e3a3534342c2827222222191a161a181b991e1e171a18191aff1a1eff22ff2628ff27191a14140c1010100dff1414ff181aff1e1c161a18191aff1e191a14140c1010100dff1414ff181aff1e1e161a18191aff1eff1c9c2222222225a1262828ff2c2cff30303030ff3236ff383a3027222222221e1c1a18191a16ff1e141410100d0c10ff1414ff181a191aff1e1e1a18191a16ff1e141410100d0c10ff1414ff181a191affff1c9c25a1262828ff282426282827ff2c2c2cff303030ff3635363434b4373a3534343236ff383a37ff38b83e40c0434444ff424848484244423e363a3a3632363534ff3a363534363030302c2c2c2628282725ff2826271a18191a1414100d0a1010ff1414ffff1e171a18191aff1e1e1a18191a1414100d0c1010ff1414ffff1e171a18191aff1e1eff1d9d22222222ff222629a7ff30ff36b6353a3a363030302e2c2c282627222222221e1a18191a17ff1e1e191a14140a1010100dff1414ff1a18ff1e1a18191a17ff1e1e191a14140c1010100dff1414ff1a18ffff1d9dff2226ff2627221e1a18191a161b991e1e191a171a18ff18ff222222ff2828ff2aff33af363534ff3aff39b93e3e3eff414345c3423e3e3e3a3534363336ff3a3a3027222222221e1e1a18191a17ff1e1bffff262828ff2526282827ff2c2c2cff303030ff36353434ffff3eff434444423e3e3e3a3534362e2a2c2c27221e18191a171aff1e1e1a14140d0a101010ff1414ff1a1819ff1e18191a171aff1e1e1a14140d0c101010ff1414ff1a1819ffff1d9d222222ff24262828ff22222218191a161a1b991e1e1a171a1819ff1a1eff22ff28282627ffff2a303030ff36ff3a3a3027222222221e1e1a18191a17ff1a1e161a18191a1b99ffff262828ff221e1c1a18191a16ff1e0c1010100dff14141414ff181a191aff1e1e1a18191a16ff1e0c1010100dff14141414ff181a191affff1c9c22222225a126282827ff2c2c2cff303030ff3236353434ffff3e3e3e3e3a353436302a2c2c2724262828ff22222218191a161aff1e1e1a1eff22ff28282627ff2aaa303030ff36ff363a3a3236353434ffff3eff3dbd42444444c443c34848484444423e3c3e3e3a34343030302c2c282722221e191a171a18ff1a1e18191a161a1b991eff2222ff2628ff2722222222191a161a18ff1e1a191a14141010100d0cff1414ff18ff1e1c191a161a18ff1e1a191a14141010100d0cff1414ff18ff1e1eff1c9c25a1262828ff2cff30ff323635ff383a363536343030302c272222221a161a1819ff1e191a1414100d0c1010ff1414ff181aff1e1c1a161a1819ff1e191a1414100d0c1010ff1414ff181aff1e1eff1c9c2225a1262828ff282426282827ff2c2cff30ff34b4373a3434323635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand024 : SeedCover 225000000000 226041666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1182
      0x42363a3a3436323635ff3a302c2c2628282725ff282627221e1e191a141410100d0c10ff1414ff1a18ff1e18191a171affff222222ff242629a72cff303030ff3635343636b6353a3a34362e2c2826271e1e1a14140d0c101010ff1414ff1a1819ff1e191a171a18ffff22222222ff2426ff262722221e1a171a1819ff1a1e191a161a181b991eff2222ff2828ff2a2cff30303033af3635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343632ff3a3a373aff3e3e3e3e3635343630302e2a2c2c262826272222221a18191a141414140c1010100dffffff1e171a18191aff1e1eff22ff22ff2826271a18191a17ff181e1b1e1eff22222222ff28ffff3033afff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2c26282827221e18191a161a1b991e1e1a171a1819ff18ff222222ffff2828272526ff2c2c2cff2bab30ff363534ff3aff3e3e3eff3cbc434244443e3635343630302e2a2c2c2628282724ff2826271a1e161a18191aff1e1eff22222222ff28ffff30ffff3a3a3430363534ff3aff3e3e3eff43ff42c245423c3e3e3a3534342c2827222222191a161a181b991e1e171a18191aff1a1eff22ff2628ff27191a14140c1010100dff1414ff181aff1e1e161a18191aff1eff2222222225a1262828ff2c2cff30303030ff3236ff383a3027222222221e1e1a18191a16ff1e141410100d0c10ff1414ff181a191affff25a1262828ff282426282827ff2c2c2cff303030ff3635363434b4373a3534343236ff383a37ff38b83e40c0434444ff424848484244423e363a3a3632363534ff3a363534363030302c2c2c2628282725ff2826271a18191a1414100d0c1010ff1414ffff1e171a18191aff1e1eff22222222ff242629a7ff30ff36b6353a3a363030302e2c2c282627222222221e1a18191a17ff1e1e191a14140c1010100dff1414ff1a18ffffff2426ff2627221e1a18191a161b991e1e191a171a18ff1aff222222ff2828ff2aff33af363534ff3aff39b93e3e3eff414345c3423e3e3e3a3534363336ff3a3a3027222222221e1e1a18191a17ff1e1bffff262828ff2526282827ff2c2c2cff303030ff36353434ffff3eff434444423e3e3e3a353436302a2c2c2724262828ff22222218191a161a1b991e1e1a171a1819ff1a1eff22ff28282627ff2a2c2c2724262828ff22222218191a161aff1e1e1a1eff22ff28282627ffff2aaa303030ff36ff3a3a3027222222221e1e1a1e161a18191a1b99ffff262828ff221e1e1a18191a16ff1e0c1010100dff14141414ff181a191affff22222225a126282827ff2c2c2cff303030ff3236353434ffff3e3e3e3e3a363a3a3236353434ffff3eff3dbd42444444c443c34848484444423e3c3e3e3a34343030302c2c282722221e191a171a18ff1a1e18191a161a1b991eff2222ff2628ff2722222222191a161a18ff1e1a191a14141010100d0cff1414ff18ff1e1eff25a1262828ff2cff30ff323635ff383a363536343030302c272222221a161a1819ff1e191a1414100d0c1010ff1414ff181aff1e1eff2225a1262828ff282426282827ff2c2cff30ff34b4373a3434323635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand025 : SeedCover 226041666666 227083333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 764
      0x42363a3a3436323635ff3a302c2c2628282725ff282827242629a72cff303030ff36353436ff353a3a34362e2c2828272426ff262722221e1a1e191a161a181b991eff2222ff2828ff2a2cff30303033af3635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343632ff3a3a373aff3e3e3e3e3635343633ff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2c26282827221e1b1e1e1a171a1819ff18ff222222ffff2828272526ff2c2c2cff2bab30ff36353437b53aff3e3e3eff3cbc434244443e3635343630302e2a2c2c2628282724ff2826271a1e161a18191a1b991e1eff22222222ff28ffff2a30ffff3a3a3432363534ff3aff3e3e3eff43ff42c245423e3e3e3a3534342c28272222221b1e1e171a18191aff1a1eff22ff2628ff2725262828ff2c2cff30303030ff3236ff383a302725262828ff282426282827ff2c2c2cff303030ff3635363434b43a3534343236ff383a37ff38b83e40c0434444ff444848484244423e363a3a3632363534ff3a363534363030302c2c2c2628282725ff282827242629a7ff30ffff353a3a363030302e2c2c2828272426ff2627221e1a18191a161b991e1e1aff222222ff2828ff2aff33af363534ff3aff39b93e3e3eff414345c3423e3e3e3a3534363336ff3a3a3027222222221e1e1a18191a17ff181e1bffff262828ff2526282827ff2c2c2c2bab303030ff36353434ffff3eff434444423e3e3e3a353436302a2c2c2724262828ff22222218191a161a1b991e1e1a1eff22ff28282627ff2a2c2c2724262828ff22222218191a161aff1e1e1a1eff22ff28282627ffff2aaa303030ff36ff343a3a3236353434ffff3e3e3e3e3a363a3a3236353434ffff3eff3dbd42444444c443c34848484444423e3e3e3e3a34343030302c2c282722221e191a171a18ff1a1e1b1eff2222ff2628ff2725262828ff2cff30ff323635ff383a363536343030302c2725262828ff282426282827ff2c2cff30ff34b43a3434323635ff383a37ff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand026 : SeedCover 227083333333 228125000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1006
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c2628282725ff26282827242629a72cff303030ff36353436ff353a3a3436302c2828272426ff262722221e1a1e191a161a181b991eff2222ff2828ff2a2c2c2828272426ff262722221e1a1e191a161a18ff1eff2222ff2828ff2a2cff2aaa30303033af3635ff3aff39b93e3e3e3eff41434244ff4848464244443e3635343633ff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2c26282827221e1b1e1e1a171a1819ff18ff222222ffff2828272526ff2c2c2cff2bab30ff36353437b53aff3e3e3eff434244443e363534363030302a2c2c2628282724ff2826271a1e161a18191a1b991e1eff22222222ff28ff2a2c2c2628282724ff2826271a1e161a18191aff1e1eff22222222ff28ffff2aaa30ffff343a3a3432363534ff3aff3e3e3eff43ff42c245423e3e3e3a3534342c28272222221b1e1e171a18191aff1eff22ff2628ff2725262828ff2c2c2c28272222221b1e1e171a18191aff1a1eff22ff2628ff2725262828ff2c2cff2bab30303030ff3236ff383a302725262828ff28242628282729a72c2c2cff303030ff3635363434b43a3534343236ff383a30282426282827ff2c2c2cff303030ff36353634ffff38b83e40c0434444ff444848484244423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2628282725ff26282827242629a7ff30ffff353a3a36303030302c2c2828272426ff2627221e1a18191a161b991e1e1aff222222ff2828ff2a2c2c2828272426ff2627221e1a18191a16ff1e1e1aff222222ff2828ff2aff2aaa33af363534ff3aff39b93e3e3eff414345c3423e3e3e3a3534363336ff3a3a3027222222221e1e1a18191a17ff1e1bffff262828ff2526282827ff2c2c2c27222222221e1e1a18191a17ff1a1e1bffff262828ff2526282827ff2c2c2cff2bab303030ff3635343437b5ff3eff434444423e3e3e3a353436302a2c2c2724262828ff22222218191a161a1b991e1e1a1eff22ff28282627ff2a2c2c2724262828ff22222218191a161aff1e1e1a1eff22ff28282627ffff2aaa303030ff36ff363a3a3236353436ffff3eff42444444c443c34848484444423e3e3e3e3a34343030302c2c282722221e191a171a18ff1e1b1eff2222ff2628ff2725262828ff2c2c2c282722221e191a171a18ff1a1e1b1eff2222ff2628ff2725262828ff2cff2bab30ff323635ff383a363536343030302c2725262828ff28242628282729a72c2cff30ff34b43a3434323635ff383a363536343030302c282426282827ff2c2cff30ffffff38b840c043ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand027 : SeedCover 228125000000 229166666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 956
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c2628282725ff28282827242629a72cff303030ff36353436ff3a3a3436302c2828272426ff262722221e1a1e1b1eff2222ff2828ff2a2c2c2828272426ff262722221e1a1e191a161a18ff1eff2222ff2828ff2c2cff2aaa30303033af3635ff3aff39b93e3e3e3eff40434244ff4848464244443e3635343633ff3a3a3430303026282827221e1b1e1e1a171a1819ffff222222ffff2828272526ff2c2c2c26282827221e1b1e1e18ff222222ffff2828272526ff2c2c2cff2bab30ff36353437b53aff3e3e3eff434244443e363534363030302a2c2c2628282724ff2826271a1e1b1e1eff22222222ff28ff2c2c2c2628282724ff2826271a1e161a18191aff1e1eff22222222ff28ffff2aaa3033afff343a3a3632363534ff3aff3e3e3eff43ff42c245423e3e3e3a3534342c28272222221b1e1e171a18191aff1eff22ff2628ff2725262828ff2c2c2c28272222221b1e1e1a1eff22ff2628ff2725262828ff2c2cff2bab30303030ff3236ff383a302725262828ff28242628282729a72c2c2cff303030ff36353634ff3a3534363236ff383a30282426282827ff2c2c2cff303030ff36353634ffff38b83e41bd434444ff444848484444423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2628282725ff28282827242629a7ff30ffff3a3a36303030302c2c2828272426ff2627221e1b1e1e1aff222222ff2828ff2a2c2c2828272426ff2627221e1a18191a16ff1e1e1aff222222ff2828ff2cff2aaa33af363534ff3aff39b93e3e3eff404345c3423e3e3e3a3534363336ff3a3a3027222222221e1e1a18191a17ff1e1bffff262828ff2526282827ff2c2c2c27222222221e1e1a1e1bffff262828ff2526282827ff2c2c2cff2bab303030ff303635343437b5ff3eff434444423e3e3e3a353436302a2c2c2724262828ff2222221b1e1e1a1eff22ff28282627ff2c2c2c2724262828ff22222218191a161aff1e1e1a1eff22ff28282627ffff2aaa303030ff36ff363a3a3236353436ffff3eff42444444c443c34848484444423e3e3e3e3a34343030302c2c282722221e191a171a18ff1e1b1eff2222ff2628ff2725262828ff2c2c2c282722221e1a1e1b1eff2222ff2628ff2725262828ff2cff2bab30ff323635ff383a363536343030302c2725262828ff28242628282729a72c2cff30ffff3a3436323635ff383a363536343030302c282426282827ff2c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand028 : SeedCover 229166666666 230208333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 864
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c2628282725ff28282827242629a72cff303030ff36353436ff3a3a3436302c2828272426ff262722221e1a1e1b1eff2222ff2828ff2a2c2c2828272426ff262722221e1a1e1b1eff2222ff2828ff2c2cff2aaa30303033af3635ff3aff39b93e3e3e3eff40434244ff4848464244443e3635343633ff3a3a3430303026282827221e1b1e1e18ff222222ffff2828272526ff2c2c2cff2b30ff36353437b53aff3e3e3eff434244443e363534363030302a2c2c2628282724ff2826271a1e1b1e1eff22222222ff28ff2c2c2c2628282724ff2826271a1e1b1e1eff22222222ff28ffff2aaa3033afff363a3a3632363534ff3aff3e3e3eff43ff42c245423e3e3e3a3534362c28272222221b1e1e181eff22ff2628ff2725262828ff2c2c2c28272222221b1e1e1a1eff22ff2628ff2725262828ff2c2cff2bab30303030ff3236ff383a302725262828ff28242628282729a72c2c2cff303030ff36353634ff3a3534363236ff383a30282426282827ff2c2c2cff303030ff36353634ffff38b83e41bd434444ff444848484444423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2628282725ff28282827242629a7ff30ffff3a3a36303030302c2c2828272426ff2627221e1b1e1e1aff222222ff2828ff2a2c2c2828272426ff2627221e1b1e1e1aff222222ff2828ff2cff2aaa33af363534ff3aff39b93e3e3eff404345c3423e3e3e3a3534363336ff3a3a3027222222221e1e181e1bffff262828ff2526282827ff2c2c2c27222222221e1e1a1e1bffff262828ff2526282827ff2c2c2cff2bab303030ff303635343437b5ff3eff434444423e3e3e3a353436302c2c2c2724262828ff2222221b1e1e1a1eff22ff28282627ff2aaa303030ff36ff363a3a3236353436ffff3eff42444444c443c34848484444423e3e3e3e3a34363030302c2c282722221e181e1b1eff2222ff2628ff2725262828ff2c2c2c282722221e1a1e1b1eff2222ff2628ff2725262828ff2cff2bab30ff323635ff383a363536343030302c2725262828ff28242628282729a72c2cff30ffff3a3436323635ff383a363536343030302c282426282827ff2c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand029 : SeedCover 230208333333 231250000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 628
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c2628282725ff28282827242629a72cff303030ff36353436ff3a3a3436302c2828272426ff262722221e1a1e1b1eff2222ff2828ff2c2cff30303033af3635ff3aff39b93e3e3e3eff40434244ff4848464244443e3635343633ff3a3a373aff3e3e3eff434244443e363534363030302c2c2c2628282724ff2826271a1e1b1e1eff22222222ff28ffff3033afff363a3a3632363534ff3aff3e3e3eff43ff42c245423e3e3e3a3534362c28272222221b1e1e1a1eff22ff2628ff2725262828ff2c2cff30303030ff3236ff383a302725262828ff28242628282729a72c2c2cff303030ff36353634ff3a3534363236ff383a30282426282827ff2c2c2cff303030ff36353634ffff38b83e41bd434444ff444848484444423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2628282725ff28282827242629a7ff30ffff3a3a36303030302c2c2828272426ff2627221e1b1e1e1aff222222ff2828ff2cff33af363534ff3aff39b93e3e3eff404345c3423e3e3e3a3534363336ff3a3a3027222222221e1e1a1e1bffff262828ff2526282827ff2c2c2cff303030ff323635343437b5ff3eff434444423e3e3e3a363a3a3236353436ffff3eff42444444c443c34848484444423e3e3e3e3a34363030302c2c282722221e1a1e1b1eff2222ff2628ff2725262828ff2cff30ff323635ff383a363536343030302c2725262828ff28242628282729a72c2cff30ffff3a3436323635ff383a363536343030302c282426282827ff2c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand030 : SeedCover 231250000000 232291666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 458
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c2628282725ff28292cff303030ff36353436ff3a3a3436333635ff3aff39b93e3e3e3eff40434244ff4848464244443e3635343633ff3a3a373aff3e3e3eff434244443e3635343633ff363a3a3632363534ff3aff3e3e3eff43ff42c2423e3e3e3a3534363236ff383a3028242628282729a72c2c2cff303030ff36353634ff3a3534363236ff383a30282426282827ff2c2c2cff303030ff36353634ffff38b83e41bd434444423e3e3e3a3534363336ff3a3a37ff3eff434444ff44c44848484244443e363a3a3632363534ff3aff3e3e3eff434444423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2628282725ff2829ff30ffff3a3a3633363534ff3aff39b93e3e3eff4043ff45c3423e3e3e3a3534363336ff3a3a323635343637b5ff3eff434444423e3e3e3a363a3a3236353436ffff3eff424444ff43c34848484444423e3e3e3e3a3436323635ff383a363536343030302c28242628282729a72c2cff30ffff3a3436323635ff383a363536343030302c282426282827ff2c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand031 : SeedCover 232291666666 233333333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 420
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c2628282725ff28292cff303030ff36353436ff3a3a3436333635ff3aff39b93e3e3e3eff40434244ff4848464244443e3635343633ff363a3a363236353437b53aff3e3e3eff4342c2423e3e3e3a3534363236ff383a3028242628282729a72c2c2cff303030ff36353634ff3a3534363236ff383a30282426282827ff2c2c2cff303030ff36353634ffff38b83e4041bd434444423e3e3e3a3534363336ff3a3a37ff3eff434444ff44c44848484244443e363a3a3632363534ff3aff3e3e3eff434444423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2628282725ff2829ff30ffff3a3a3633363534ff3aff39b93e3e3eff404143ff45c3423e3e3e3a3534363336ff343a3a323635343637b5ff3eff434444ff434848484444423e3e3e3e3a3436323635ff383a363536343030302c28242628282729a72c2cff30ffff3a3436323635ff383a363536343030302c282426282827ff2c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand032 : SeedCover 233333333333 234375000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 394
      0x42302c2c2628282725ff292cff303030ff36353436ff3a3a3436333635ff3a302c2c28292cff303030ff36353436ff3a3a3436333635ff3aff39b93e3e3e3eff40434244ff4848464244443e3635343633ff363a3a363236353437b53aff3e3e3eff43ff423e3e3e3a3534363236ff383a3028292c2c2cff303030ff36353634ff3a3534363236ff3a3a30282426282827ff2c2c2cff303030ff36353634ffff38b83e4041bd434444423e3e3e3a3534363336ff3a3a37ff3eff434444ff44c44848484244443e363a3a3632363534ff3aff3e3e3eff434444423e363534363030302c2c2c2628282725ff29ff30ffff3a3a3633363534ff3a363534363030302c2c2c2829ff30ffff3a3a3633363534ff3aff39b93e3e3eff404143ff45c3423e3e3e3a3534363336ff363a3a323635343637b5ff3eff434444ff4848484444423e3e3e3e3a3436323635ff383a363536343030302c28292c2cff30ffff3a3436323635ff3a3a363536343030302c282426282827ff2c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand033 : SeedCover 234375000000 235416666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 522
      0x42302c2c2628282725ff26292cff303030ff36353436ff3a3a3436333635ff3a302c2c28292cff303030ff36353436ff3a3a3436333635ff3aff39b93e3e3e3eff40434444ff4848464244443e3635343633ff363a3a363236353437b53aff3e3e3eff43ff423e3e3e3a3534363236ff383a3028292c2c2cff303030ff36353634ff3a3534363236ff3a3a3028242628282729a72c2c2cff303030ff36353634ffff38b83e4041bd434444423e3e3e3a3534362e30303030ff3336ff3a3a3027222222221e1e1a18191a1414141414ffff1e141a1a191affffff262828ff2222222220ff26282827ff2c2c2cff303030ff36353634ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222022ffff2826271a18191a17ff1e1412141414ff1a18191aff1e1eff22222222ff28ffff30ff36b63a3a363030302e3032b2363534ff3aff3e3e3eff434444423e363534363030302c2c2c2628282725ff2629ff30ffff3a3a3633363534ff3a363534363030302c2c2c2829ff30ffff3a3a3633363534ff3aff39b93e3e3eff404143ff45c3423e3e3e3a3534363336ff363a3a323635343637b5ff3eff434444ff4848484444423e3e3e3e3a3436323635ff383a363536343030302c28292c2cff30ffff3a3436323635ff3a3a363536343030302c28242628282729a72c2cff30ffffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand034 : SeedCover 235416666666 236458333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 394
      0x42302c2c28292cff303030ff36353436ff3a3a3436333635ff3aff393e3e3e3eff40434444ff4848464244443e3635343633ff363a3a363236353437b53aff3e3e3eff43ff423e3e3e3a3534363236ff3a3a3028292c2c2cff303030ff36353634ff38b83e4041bd434444423e3e3e3a3534362e30303030ff3336ff3a3a3027222222221e1e1a18191a1414141414ffff1e161a1a191affffff262828ff2222222220ff26282827ff2c2c2cff303030ff36353634ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222022ffff2828271a18191a17ff1e1414141414ff1a18191aff1e1eff22222222ff28ffff30ff36b63a3a363030302e3032b2363534ff3aff3e3e3eff434444423e363534363030302c2c2c2829ff30ffff3a3a3633363534ff3aff393e3e3eff404143ff45c3423e3e3e3a3534363336ff363a3a323635343637b5ff3eff434444ff4848484444423e3e3e3e3a3436323635ff3a3a363536343030302c28292c2cff30ffff38b841bd43ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand035 : SeedCover 236458333333 237500000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 280
      0x4240434444ff4848464244443e3635343633ff363a3a363236353437b53aff3e3e3eff43ff424041434444423e3e3e3a3534362e30303030ff3336ff3a3a3027222222221e1e1a18191a1414141414ffff181e161a1a1414141414ff191affffff262828ff2222222222ff26282827ff2c2c2cff303030ff36353634ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222022ffff2828271a14121414141898191a17ff1e1414141414ff1a18191a1b991e1eff22222222ff28ffff30ff36b63a3a363030302e3032b2363534ff3aff3e3e3eff43444442404143ff45c3423e3e3e3a3534363336ff363a3a323635343637b5ff3eff434444ff4848484444424143ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand036 : SeedCover 237500000000 238541666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 268
      0x4240434444ff4848484244443e363a3a363236353437b53aff3e3e3eff43ff424041434444423e3e3e3a3534362e30303030ff3336ff3a3a3027222222221e1e1a18191a1414141414ffff1a1e161a1a1414141414ff191affffff262828ff2222222222ff26282827ff2c2c2cff303030ff36353636ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222022ffff2828271a14121414141898191a17ff1e1414141414ff1a18191a1b991e1eff22222222ff28ffff30ff36b63a3a363030302e3032b2363534ff3aff3e3e3eff43444442404143ff45c3423e3e3e3a3534363336ff363a3a37ff3eff434444ff4848484444424143ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand037 : SeedCover 238541666666 239583333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 284
      0x4240434444ff4848484244443e363a3a363236353437b53aff3e3e3eff43ff424041434444423e3e3e3a3534362e30303030ff3336ff3a3a3027222222221e1e1a18191a1414141414ffff1a1e161a1a1414141414ff191affff25a1222222222026a62828ff2222222222ff26282827ff2c2c2cff303030ff3036353636ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222022ffff28282222222222ff271a14121414141898191a17ff1e1414141414ff1a18191a1b991e1eff22222222ff2228ffff3033af36b63a3a363030302e3032b2363534ff3aff3e3e3eff43444442404143ff45c3423e3e3e3a3534363336ff363a3a37ff3eff434444ff4848484444424143ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand038 : SeedCover 239583333333 240625000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 284
      0x4240434444ff4848484244443e363a3a373aff3e3e3eff43ff423c3e3e3e3e40c041434444423e3e3e3a3534362e30303030ff3336ff343a3a3027222222221e1e1a18191a1414141414ffff1a1e161a1a1414141414ff1affff25a1222222222026a62828ff2222222222ff26282827ff2c2c2cff303030ff3036353636ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222222ffff28282222222222ff271a1412141414ff191a17ff1e1414141414ff1a18191a1b991e1eff22222222ff2228ffff3033af36b63a3a363030302e3032b236353437b53aff3e3e3eff434444423e3c3e3e3e40c04143ff45c3423e3e3e3a363a3a37ff3eff434444ff4848484444424143ff4cc746c647c74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand039 : SeedCover 240625000000 241666666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 210
      0x423c3e3e3e3e40c041434444423e3e3e3a3534363030303030ff3336ff363a3a3027222222221e1e1a1e161a1a1414141414ff1affff25a1222222222026a62828ff2222222222ff26282827ff2c2c2cff303030ff3236353636ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222222ffff28282222222222ff271a1412141414ff191a17ff1e1b1e1eff22222222ff2428ffff3033af36b63a3a363030302e3032b236353437b53aff3e3e3eff434444423e3c3e3e3e40c04143ff45c34c46c6474c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup01 : SeedCover 220833333333 241666666666 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand020 certifiedBand021) (SeedCover.join certifiedBand022 (SeedCover.join certifiedBand023 certifiedBand024))) (SeedCover.join (SeedCover.join certifiedBand025 certifiedBand026) (SeedCover.join certifiedBand027 (SeedCover.join certifiedBand028 certifiedBand029)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand030 certifiedBand031) (SeedCover.join certifiedBand032 (SeedCover.join certifiedBand033 certifiedBand034))) (SeedCover.join (SeedCover.join certifiedBand035 certifiedBand036) (SeedCover.join certifiedBand037 (SeedCover.join certifiedBand038 certifiedBand039)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand040 : SeedCover 241666666666 242708333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 168
      0x423c3e3e3e3e40c041434444423e3e3e3a3534363030303030ff3336ff363a3a302725222222222026a62828ff2222222222ff2628282729a72c2c2cff303030ff3236353636ff37ff3eff434444ff44c44848484244443e363534363030302c2c2c262828272222222222ffff2628282222222222ff272428ffff3033af36b63a3a36303030303032b236353437b53aff3e3e3eff434444423e3c3e3e3e40c04143ff45c34cc74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand041 : SeedCover 242708333333 243750000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 166
      0x423c3e3e3e3e40c041434444423e3e3e3a3534363030303030ff36ff363a3a302725222222222026a62828ff2222222222ff2628282729a72c2c2cff303030ff3236353636ff37ff3eff434444ff44c44848484444443e363534363030302c2c2c262828272222222222ffff2828282222222222ff272428ffff3033af36b63a3a363030303030ff36353437b53aff3e3e3eff434444423e3c3e3e3e40c04143ff45c34cc74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand042 : SeedCover 243750000000 244791666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 166
      0x423c3e3e3e3e40c041434444423e3e3e3a3534363030303030ff36ff363a3a302725222222222026a62828ff2222222222ff2628282729a72c2c2cff303030ff3236353636ffff3e41bd434444ff44c44848484444443e363534363030302c2c2c262828272222222222ffff2828282222222222ff272428ffff3033afff3a3a363030303030ff36353437b53aff3e3e3eff3e434444423e3c3e3e3e40c04143ff45c34cc74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand043 : SeedCover 244791666666 245833333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 176
      0x423c3e3e3e3e40c041434444423e3e3e3a3534363030303030ff36ff363a3a3027252222222220ff2828ff2222222222ff2628282729a72c2c2cff303030ff32363030303030ff353636ffff3e41bd434444ff44c44848484444443e3635303030302e34b4363030302c2c2c262828272222222222ffff2828282222222222ff2428ffff3033afff3a3a363030303030ff36353437b53aff3e3e3eff3e434444423e3c3e3e3e40c04143ff45c34cc74c) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand044 : SeedCover 245833333333 246875000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 308
      0x4848423e3e3e3e3c40c043444445c34444423a3a3030303030ff3536363030302c2c282827252220222222ffff292cff30ff3236ff3a3030303030ff36353436ffff3e3e3e3e41bd4344c448423e3e3e3e3e40c041434444423e3e3e3a3534363030303030ff36ff363a3a3027252222222220ff2828ff292c2c2cff303030ff32363030303030ff353636ffff3e41bd434444ff44c44848484444443e3635303030302e34b4363030302c2c2c2828282222222222ff2428ffff3033afff3a3a363030303030ff36353437b53aff3e3e3eff40434444423e3e3e3e3e40c04143ff45c348443e3e3e3e363534363030303030ffff3a36302c282222222222ff24282828ff2c2cff30303033af3635302e30303034b4ff3a3affff40434444ff454444423e3e3e3e3eff4143ff444848ff4dc74ccc) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand045 : SeedCover 246875000000 247916666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 314
      0x4848423e3e3e3e3e40c04143444445c34444423a3a3030303030ff3536363030302c2c282827252220222222ffff292cff30ff3236ff3a3030303030ff36353436ff36ff3e3e3e3e41bd4344c448423e3e3e3e3e40c041434444423e3e3e3a3534363030303030ff36ff363a3a3027252222222220ff2828ff292c2c2cff303030ff32363030303030ff353636ffff3e41bd434444ff44c44848484444443e3635303030302e34b4363030302c2c2c2828282222222222ff2428ffff3033afff3a3a363030303030ff36353437b53aff3e3e3eff40434444423e3e3e3e3e40c04143ff45c348443e3e3e3e363534363030303030ff37b53a36302c282222222222ff24282828ff2c2cff30303033af3635302e30303034b4ff3a3affff40434444ff454444423e3e3e3e3e40c04143ff444848ff484dc74c4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand046 : SeedCover 247916666666 248958333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 222
      0x4848423e3e3e3e3eff43444445c34444423a3a3030303030ff3536363236ff3a3030303030ff36353436ff36ff3e3e3e3e41bd4344c448423e3e3e3e3eff434444423e3e3e3a3534363030303030ff36ff363a3a32363030303030ff353636ffff3e41bd434444ff44c44848484444443e3635303030302e34b43633ff3a3a363030303030ff36353437b53aff3e3e3eff40434444423e3e3e3e3eff43ff45c348443e3e3e3e363534363030303030ff37b53a36333635302e30303034b4ff3a3affff40434444ff454444423e3e3e3e3eff43ff444848ff4a4dc74c4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand047 : SeedCover 248958333333 250000000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 246
      0x4848423e3e3e3e3eff43444445c344443e3e3c3e3e42c23a3a3030303030ff3536363236ff3a3030303030ff36353436ff36ff3e3e3e3e41bd4344c448423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3a3534363030303030ff36ff363a3a32363030303030ff353636ffff3e41bd434444ff44c44848484444443e3635303030302e34b43633ff3a3a363030303030ff36353437b53aff3e3e3eff403e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e363534363030303030ff37b53a36333635302e30303034b4ff3a3affff403e3e3e3e3eff434444ff454444423e3e3e3e3eff43ff444848ff4a4dc74c4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand048 : SeedCover 250000000000 251041666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 246
      0x4848423e3e3e3e3eff43444445c344443e3e3c3e3e42c23a3a3030303030ff3536363236ff3a3030303030ff36353436ff36ff3e3e3e3e41bd4344c448423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3a3534363030303030ff36ff363a3a32363030303030ff353636ffff3e41bd434444ff44c44848484444443e3635303030302e34b43633ff3a3a363030303030ff36353437b53aff3e3e3eff403e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e363534363030303030ff37b53a36333635302e30303034b4ff3a3affff403e3e3e3e3eff434444ff454444423e3e3e3e3eff43ff444848ff4a4dc74c4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand049 : SeedCover 251041666666 252083333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 274
      0x4848423e3e3e3e3eff43444445c344443e3e3c3e3e42c23a3a3030303030ff36363236ff3a3030303030ff36353436ff36ff3e3e3e3e41bd4344c44848484644443e3e3e3e3eff3e43ff48423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3a3534363030303030ff36ff363a3a32363030303030ff3636ffff3e41bd434444ff44c44848484444443e3635303030302eff3633ff3a3a363030303030ff36353437b53aff3e3e3eff403e3e3e3e3eff434444423e3e3e3e3eff43ff45c346443f3e3e3e3e3cff4244ff48484848443e3e3e3e363534363030303030ff37b53a36333635302e303030ffff3a3affff403e3e3e3e3eff434444ff454444423e3e3e3e3eff43ff444848ff4aca4dc74ccc4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand050 : SeedCover 252083333333 253125000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 242
      0x4848423e3e3e3e3eff43444445c344443e3e3c3e3e42c23a3a3030303030ff36363236ff3a36ff3e3e3e3e41bd4344c44848484644443e3e3e3e3eff3a3e3e3e3e3ebe43ff48423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3a363a3a32363030303030ff3636ffff3e41bd434444ff44c44848484444443e3635303030302eff3633ff3a3a373aff3e3e3eff403e3e3e3e3eff434444423e3e3e3e3eff43ff45c346443e3e3e3e3eff3f3e3e3e3e3cff4244ff48484848443e3e3e3e373a36333635302e303030ffff3a3affff403e3e3e3e3eff434444ff454444423e3e3e3e3eff43ff444848ff4aca4dc74ccc4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand051 : SeedCover 253125000000 254166666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 276
      0x4848423e3e3e3e3eff43444445c344443e3e3c3e3e42c23a3a3030303030ff36363236ff3a36ff3e3e3e3e41bd4344c44848484644443e3e3e3e3eff3c3e3e3e3e3ebe4344443e3e3e3e3eff3c3e3e3e3eff42ff43c348423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3a363a3a32363030303030ff3636ffff3e41bd434444ff44c44848484444443e3635303030302eff3633ff3a3a373aff3e3e3eff403e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e3eff3e3e3e3e3cff4244443e3e3e3e3eff3f3e3e3e3e3cff4244ff42c248484848443e3e3e3e373a36333635302e303030ffff3a3affff403e3e3e3e3eff434444ff454444423e3e3e3e3eff43ff444848ff4aca4dc74ccc4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand052 : SeedCover 254166666666 255208333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=3)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 240
      0x4848443e3e3e3e3c40c0434444423e3e3e3e3eff434444ff45c344443e3e3c3e3e42c24143ff4848484644443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3e3ebe4344443e3e3e3e3eff3c3e3e3e3eff42ff43c348423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3e3eff41434444ff44c44848484444443e3c3e3e3e40c03e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e3eff3e3e3e3e3cff4244443e3e3e3e3eff3f3e3e3e3e3c3e3e3e3e3cff3dbd4244ff42c24848484844403e3e3e3e3eff434444ff4444423e3e3e3e3eff434444423e3e3e3e3eff4143ff44c44848ff4aca4dc74ccc4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand053 : SeedCover 255208333333 256250000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=3)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 252
      0x4848443e3e3e3e3cff434444423e3e3e3e3eff434444ff45c344443e3e3c3e3e42c23e3e3e3e3eff4143ff4848484644443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3e3ebe4344443e3e3e3e3eff3c3e3e3e3eff42ff43c34248423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3e3eff41434444ff44c44848484444443e3c3e3e3e40c03e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e3eff3e3e3e3e3cff4244443e3e3e3e3eff3f3e3e3e3e3c3e3e3e3e3eff3dbd424443c342c248484848443e3e3e3e3c40c03e3e3e3e3eff434444ff4444423e3e3e3e3eff434444423e3e3e3e3eff43ff44c44848ff4aca4dc74ccc4bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand054 : SeedCover 256250000000 257291666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=3)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 318
      0x4848443e3e3e3e3cff434444423e3e3e3e3eff434444ff45c344443e3e3c3e3e42c23e3e3e3e3eff4143ff4848484644443e3e3e3e3eff3e43ff4848484644443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3e3ebe4344443e3e3e3e3eff3c3e3e3e3eff4244443e3e3e3e3eff3c3e3e3e3eff42ff43c342c248423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3e3eff41434444ff44c44848484444443e3c3e3e3e40c03e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4244443e3e3e3e3eff3f3e3e3e3e3c3e3e3e3e3eff3dbd4244ff43c342c248484848443f3e3e3e3e3eff4244ff48484848443e3e3e3e3c40c03e3e3e3e3eff434444ff4444423e3e3e3e3eff434444423e3e3e3e3eff43ff44c44848ff4aca47c74dc74ccc46c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand055 : SeedCover 257291666666 258333333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=3)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 332
      0x4848443e3e3e3e3cff434444423e3e3e3e3eff434444ff45c344443e3e3c3e3e42c23e3e3e3e3eff4143ff4848484644443e3e3e3e3eff3e43ff4848484844443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3e3ebe4344443e3e3e3e3eff3c3e3e3e3eff4244443e3e3e3e3eff3c3e3e3e3e3c3e3e3e3eff3dbd42ff43c342c248423e3e3e3e3eff4344443c3e3e3e3e42c23e3e3e3e3eff41434444ff44c44848484444443e3c3e3e3e40c03e3e3e3e3eff434444423e3e3e3e3eff43ff45c348443e3e3e3e3e3e3e3e3e3eff3cbc3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4244443e3e3e3e3eff3f3e3e3e3e3c3e3e3e3e3eff3dbd4244ff43c342c248484848443f3e3e3e3e3eff4244ff48484848443e3e3e3e3c40c03e3e3e3e3eff434444ff4444423e3e3e3e3eff434444423e3e3e3e3eff43ff44c44848ff4aca47c74dc74ccc46c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand056 : SeedCover 258333333333 259375000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 342
      0x4848443e3e3e3e3cff434444ff4544443e3e3c3e3e423ebe3e3e3e3e3eff4143ff4848484644443e3e3e3e3eff3a3a3536363030303030ff36ff3a3030303030ff3635303030302eff36ffff3e3e3e3e3a3e3e3e3eff3ebe43ff4848484844443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3e3c3e3e3e3eff3dbd42ff4342c2483c3e3e3e3e423ebe3e3e3e3e3eff4143444444c44848484444443e3c3e3e3e40c03e3e3e3e3eff3f43ff4548443e3e3e3e3e3e3e3e3e3eff3cbc3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3c3e3e3e3e3eff3dbd4244ff4342c248484848443e3e3e3e3e3e3e3e3e363030303030ff36362e30303030ffff3a363030303030ff363534ff3a3affff3fbd3e3e3e3e3eff4244ff48484848443e3e3e3e3c40c03e3e3e3e3eff3f434444ff4444423e3e3e3e3eff4344c44848ff4aca47c74dc74ccc46c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand057 : SeedCover 259375000000 260416666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 386
      0x4848443e3e3e3e3cff434444ff4544443e3e3c3e3e423ebe3e3e3e3e3eff4143ff4848484644443e3e3e3e3eff3a3a3536363030303030ff36ff3a3030303030ff3635303030302eff36ffff3e3e3e3e3a3e3e3e3eff3ebe43ff4848484844443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3e3e3e3e3e3eff3dbd42ff4243c34848484844443e3e3e3e3eff3e3e3e3e3eff42ff483c3e3e3e3e423ebe3e3e3e3e3eff4143444444c44848484444443e3c3e3e3e40c03e3e3e3e3eff3f43ff4546443e3e3e3e3eff3e3e3e3e3aff4344ff48484848443e3e3e3e3e3e3e3e3e3eff3cbc3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3c3e3e3e3e3eff3dbd4244ff4243c348484848443e3e3e3e3e3e3e3e3e363030303030ff36362e30303030ffff3a363030303030ff363534ff3a3affff3fbd3e3e3e3e3eff4444ff48484848443e3e3e3e3c40c03e3e3e3e3eff3f434444ff4444423e3e3e3e3eff4344c44848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand058 : SeedCover 260416666666 261458333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 420
      0x4848443e3e3e3e3cff434444ff4544443e3e3c3e3e423ebe3e3e3e3e3eff4143ff4848484644443e3e3e3e3eff3a3a3536363030303030ff36ff3a3030303030ff3635303030302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff4848484844443e3e3e3e3e3e3e3e3e3eff3cbc3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3e3e3e3e3e3e3e3e3e3eff3dbd42ff42c243c34848484844443e3e3e3e3eff3f3e3e3e3e3eff42ff483c3e3e3e3e423ebe3e3e3e3e3eff4143444444c44848484444443e3c3e3e3e40c03e3e3e3e3eff3f43ff4546443e3e3e3e3eff3e3e3e3e3c3ebe4344ff48484848443e3e3e3e3e3e3e3e3e3eff3cbc3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3e3e3e3e3e3eff3dbd4244ff42c243c348484848443e3e3e3e3e3e3e3e3e363030303030ff36362e30303030ffff3a363030303030ff363534ff3a3affff3fbd3e3e3e3e3eff4444ff48484848443e3e3e3e3c40c03e3e3e3e3eff3f434444ff4444423e3e3e3e3eff4344c44848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand059 : SeedCover 261458333333 262500000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 582
      0x4848443e3e3e3e3eff434444ff4544443e3e3c3e3e423ebe3e3e3e3e3eff4143ff4848484644443e3e3e3e3eff3c3a3a3130302c2828262224242223ff2224201a1a1414131615ff1a14ff191e1e1e1eff23ffff28221e1c1e1e1a15121410100c0c080608080704ff0cff1010ff1617931a1413161514ff18ffff232424ff2223222424ff2828ff2c2cff32ff3536363132303032ff36ff3a3132303032ff3635313230302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff4848484844443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3e3e3e3e3eff42ff42c243c34848484844443e3e3e3e3eff3f3e3e3e3e3e3dbd44ff483c3e3e3e3e423ebe3e3e3e3e3eff4143444444c44848484444443e3e3e3e3e40c03e3e3e3e3eff3f43ff4546443e3e3e3e3eff3c3e3e3e3e3c3ebe4344ff48484848443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3eff4244ff42c243c348484848443e3e3e3e3e3e3e3e3e363132313030ff36362e32313030ffff3a363032313230ff3635302c2c28262224242223ff2224201a1514141316ff1a16100e0c0406080807ff090a0cff1010ff161514ff141aff1e1e1e1eff23ff28ff221e1c1e1e171a1414131615ff181a1898ff232424ff2223222424ff282828ff2cff31323034b4ff3a3affff3fbd3e3e3e3e3e3dbd4444ff48484848443e3e3e3e3c40c03e3e3e3e3eff3f434444ff4444423e3e3e3e3eff4344c44848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup02 : SeedCover 241666666666 262500000000 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand040 certifiedBand041) (SeedCover.join certifiedBand042 (SeedCover.join certifiedBand043 certifiedBand044))) (SeedCover.join (SeedCover.join certifiedBand045 certifiedBand046) (SeedCover.join certifiedBand047 (SeedCover.join certifiedBand048 certifiedBand049)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand050 certifiedBand051) (SeedCover.join certifiedBand052 (SeedCover.join certifiedBand053 certifiedBand054))) (SeedCover.join (SeedCover.join certifiedBand055 certifiedBand056) (SeedCover.join certifiedBand057 (SeedCover.join certifiedBand058 certifiedBand059)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand060 : SeedCover 262500000000 263541666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 418
      0x4848443e3e3e3e3eff434444ff4544443e3e3c3e3e3ebe3e3e3e3e3eff4143ff4848484644443e3e3e3e3e3e3e3e3e3eff3cbc3a3a3136363132303032ff36ff3a3132303032ff3634313230302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff4848484844443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3e3e3e3e3eff42ff42c243c34848484844443e3e3e3e3eff3f3e3e3e3e3e3e3e3e3e3eff3dbd44ff483c3e3e3e3e423ebe3e3e3e3e3eff4143444444c44848484444443e3e3e3e3e40c03e3e3e3e3eff3f43ff4546443e3e3e3e3e3e3e3e3e3eff3cbc3e3e3e3e3c3ebe4344ff48484848443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3eff4244ff42c243c348484848443e3e3e3e3e3e3e3e3e363132313030ff36362e32313230ffff3a363032313230ff363430ff3a3affff3fbd3e3e3e3e3e3e3e3e3e3eff3dbd4444ff48484848443e3e3e3e3c40c03e3e3e3e3eff3f4444ff4444423e3e3e3e3eff4344c44848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand061 : SeedCover 263541666666 264583333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 532
      0x4848443e3e3e3e3eff3f434444ff4544443e3e3c3e3e3ebe3e3e3e3e3eff4143ff4848484644443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3a3a3136363132303032ff36ff3a3132303032ff3634313230302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff4848484844443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3e3e3e3e3eff42ff42c243c34848484844443e3e3e3e3e3a3a3230303231ff363031323130ff3636ff3a3230302c3130b0363030323132ff3634ffff3e3e3e3eff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc44ff483c3e3e3e3e423ebe3e3e3e3e3eff4143444444c44848484444443e3e3e3e3e40c03e3e3e3e3eff3f43ff4546443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3e3e3e3e36363230303231ff363031323130ff31ff3a36343230302e31ff363030323132ffff3a3aff3e3e3e3e3cff3ebe4344ff48484848443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3eff4244ff42c243c348484848443e3e3e3e3e3e3e3e3e363132313030ff36362e32313230ffff3a363032313230ff363430ff3a3affff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc4444ff48484848443e3e3e3e3c40c03e3e3e3e3eff3f4444ff4444423e3e3e3e3e3eff4344c44848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand062 : SeedCover 264583333333 265625000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 820
      0x4848443e3e3e3e3eff3e3e3a3a3132303032ff36303031322c2c2322242221ff28282625ff2a2cffff3636ff3a313230302cff363230303231ff3634ffff3e3e3fbd434444ff44443e3e3c3e3e3ebe3e3e3e3e3eff43ff4848484644443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3a3a3130303132ff36363132303032ff36ff3a3132303032ff363431322c28282224222123ff2228ff2c2c2c30b0302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff4848484844443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3e3e3e3e3eff42ff42c243c34848484844443e3e3e3e3e3a3a3230303231ff363031322a2c2c2c2826252422212322ff28ffff3130ff3636ff3a3230302e31ff363030323132ff3634ffff3e3e3e3eff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc44ff482e31322c2c2c2c282224222123ff222828ffff30ff363132303032ff3634ff3a3a363130303132ff36363132303032ffff3aff3e3e3e3e3c3e3e3e3e42c23ebe3e3e3e3e3eff434444ff4848484444443e3e3e3e3eff3e3e3e3e3e3e3e3e3e3a3032313230ff3634302c313230ff36ff3a3a36363032313230ff36322826252221232224ff28ff2a2c2c2cff303031ffffffff3fbd43ff46443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3e3e3e3e36363230303231ff363031323130ffff3a363432282422212322ff222828ff2c2c2c2c30b0302e31ff363030323132ffff3a3aff3e3e3e3e3cff3ebe4344ff48484848443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3eff4244ff42c243c348484848443e3e3e3e3e3e3e3e3e3631322c2c2c26252221232224ff2828ff2aff313030ff36363032313230ffff3a363032313230ff3634302c313230ffff3a3affff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc4444ff48484848443e3e3e3e3cff3e3e3e3e3eff3f4444ff44443e3e36363030323132ff363132313030ffff3a36342c2c222828282123222422ffff2c2cff302e3132ff363032313230ffff3a3aff3e3e42c23e3e3e3e3e3eff43ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand063 : SeedCover 265625000000 266666666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1280
      0x4848443e3e3e3e3eff3e3e3a3a3132303032ff36303031322c2c2322242221ff28282625ff2a2cffff3636ff3a31322c2828282224222123ff2424221c1e1e1a171a1216151414ff18ff1eff23ffff2c2c2c30b0302eff363230303231ff3634ffff3e3e3fbd434444ff44443e3e3c3e3e3ebe3e3e3e3e3eff43ff4848484644443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3a3a2c2c2c2828262224201e1e1e1e1a1514141216ff1a161affff23ff2224222123ffff2aff3130303132ff36363132303032ff36ff3a3132303032ff363431322c28282224222123ff2228ff2c2c2cff302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff4848484844443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3c3e3e3e3eff4344443e3e3e3e3eff3e3e3e3e3eff42ff42c243c34848484844443e3e3e3e3e3a3a3230303231ff363031322a2c2c2c282624201e1e1414121615ff1a161a1aff191e1eff232225a12422212322ff28282624201e1e1414121615ff1a161a1aff1e1eff2322ff2422212322ff28ff26a6ff30ff3636ff3a322c2c2c282422212322ff24221e181a171a1414121615ffff1e1c1eff2324ff2828282422212322ff24221e181a171a1414121615ff18981e1c1eff2324ff222828ff27a72c30b0302e31ff363030323132ff3634ffff3e3e3e3eff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc44ff482e31322c2c2c2c282224222123ff222828ffff30ff363132303032ff3634ff3a3a362c2828262224201e1e1e161a1a1412161514ff1aff1eff23ff2224222123ffff2a2c2cff3130303132ff36363132303032ffff3aff3e3e3e3e3c3e3e3e3e42c23ebe3e3e3e3e3eff434444ff4848484444443e3e3e3e3eff3e3e3e3e3e3e3e3e3e3a3032313230ff3634302e31322c2c2c2221232224ff221e1a1514141216ff181a17ff1e1c1eff232424ff282828ff2c30b0ff36ff3a3a36363032313230ff36322826252221232224ff28ff2a2c2c2cff303031ffffffff3fbd43ff46443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3e3e3e3e36363230303231ff363031322c282624201e1e1e1414121615ff1a161a1aff191eff232225a12422212322ff28282624201e1e1e1414121615ff1a161a1aff1eff2322ff2422212322ff28ff26a62a2c2cff3130ffff3a363432282422212322ff24221e1e181a171a1414121615ffff1e1cff2324ff2828282422212322ff24221e1e181a171a1414121615ff18981e1cff2324ff222828ff27a72c2c2c2cff302e31ff363030323132ffff3a3aff3e3e3e3e3cff3ebe4344ff48484848443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3cff4344443e3e3e3e3eff3e3e3e3e3eff4244ff42c243c348484848443e3e3e3e3e3e3e3e3e3631322c2c2c26252221232224ff2828ff2aff3030ff36363032313230ffff3a363032313230ff3634302e31322c2221232224ff221a171a1412161514ff18ff1e1c1e1eff232424ff282828ff2c2c2c30b0ffff3a3affff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc4444ff48484848443e3e3e3e3cff3e3e3e3e3eff3f4444ff44443e3e36363030323132ff3631322c2c2c201e1a1615141412ff1a161aff1e1e1eff232224ff2221232224ff282826ff2aff313030ffff3a36342c2c222828282123222422ffff2c2cff302e3132ff363032313230ffff3a3aff3e3e42c23e3e3e3e3e3eff43ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand064 : SeedCover 266666666666 267708333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1048
      0x4848443e3e3e3e3eff3e3e3e3e3e3e3e3a3a3132303032ff36303031322c2c2322242221ff28282625ff262a2cffff3636ff3a31322c2828282224222123ff2424221c1e1e181eff23ffff272c2c2cff302eff363230303231ff3634ffff3e3eff3fbd434444ff44443e3e3c3e3eff3e3e3e3e3eff43ff4848484644443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3a3a2c2c2c2828262224201e1e1e1e19ff23ff2224222123ff26a62aff30303132ff36363132303032ff36ff3a3132303032ff363431322c28282224222123ff222827a72c2c2cff302eff36ffff3e3e3e3e3c3e3e3e3eff3ebe43ff424848484844443e3e3e3e3eff3e3e3e3e3eff4342c2434848484844443e3e3e3e3e3a3a3230303231ff363031322a2c2c2c2826252422212322ff28282624201e1e191e1eff2322ff2422212322ff28ff26a6ff30ff3636ff3a322c2c2c282422212322ff24221e181e1c1eff2324ff2828282422212322ff222828ff27a72cff302e31ff363030323132ff3634ffff3e3e3e3eff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc4443c3482e31322c2c2c2c282224222123ff22282827a7ff30ff363132303032ff3634ff3a3a362c2828262224201e1e1e191eff23ff2224222123ff26a62a2c2cff30303132ff36363132303032ffff3aff3e3e3e3e3c3e3e3e3e42c23ebe3e3e3e3e3eff434444ff4848484444443e3e3e3e3eff3e3e3e3e3e3e3e3e3e3a3032313230ff3634302e31322c2c2c2221232224ff221e181e1c1eff232424ff282828ff272cffff36ff3a3a36363032313230ff36322826252221232224ff28ff262a2c2c2cff303031ffffffff3fbd43ff46443e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc3e3e3e3e36363230303231ff363031322c2826252422212322ff28282624201e1e1e191eff2322ff2422212322ff28ff26a62a2c2cff30ffff3a363432282422212322ff24221e1e181e1cff2324ff2828282422212322ff222828ff27a72c2c2c2cff302e31ff363030323132ffff3a3aff3e3e3e3e3c41bd3ebe4344ff4248484848443e3e3e3e3eff3e3e3e3e3eff434442c24348484848443e3e3e3e3e3e3e3e3e3631322c2c2c26252221232224ff2828ff262aff3030ff36363032313230ffff3a363032313230ff3634302e31322c2221232224ff22181e1c1e1eff232424ff282828ff272c2c2cffffff3a3affff3fbd3e3e3e3e3e3e3e3e3e3e3e3e3e3e3eff3dbd3cbc444443c348484848443e3e3e3e3cff3e3e3e3e3eff4444ff44443e3e36363030323132ff3631322c2c2c201e191e1e1eff232224ff2221232224ff28282626a62aff3030ffff3a36342c2c222828282123222422ff27a72c2cff302e3132ff363032313230ffff3a3aff3e3e3e3e3a3e3e42c23ebe3e3e3e3e3eff43ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand065 : SeedCover 267708333333 268750000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1668
      0x4848443f3e40403eff403e3f3f3e403e3a3a3132303032ff36323031322c2c2322242221ff2828262224201e1e1e1e1a161a1a1615141612ffffff2325a126a62a2cffff3636ff3a31322c2828282224222123ff2424221c1e1e1a171a1216151414ff18ff1eff23ff22ff272c2c2cff302eff363230303231ff3634ffff3f3eff3fbd4444ff44443f3e3c403eff40403e3f3eff42ff4848484644443f3d3e403e3f3a363231323030ff362a2c2c2c26232224201e161a1a1216151416ff1aff1e1e1eff25a12322242221ff282826a6ff32303132ff36ff3a342e31322c2c2322242221ff23242422171a1412161514ff181aff1e1c1e1effff22282828ff272c2cff30ff363132303032ff36ff3aff3e403e3f3c3e403eff3dbd3cbc3a3a2c2c2c2828262224201e1e1e1e1a1514161216ff1a161affff2325a12224222123ff26a62aff32303132ff36363132303032ff36ff3a3132303032ff363431322c28282224222123ff2424221c1e1e1615141412ff181a171aff1eff23ff2228ff272c2c2cff302eff36ffff403e3f3e3c403e3f3eff3ebe42ff424848484844443f3c3e403eff3e403e3f3dff42ff4848484844443f3f3e403e3a3a3230303231ff363031322a2c2c2c282624201e1e1416121615ff1a161a1aff1e1eff232225a12422212322ff2826a6ff32ff3636ff3a322c2c2c282422212322ff24221e181a171a1414121615ffff1e1c1eff2324ff222828ff272cff302e31ff363030323132ff3634ffff3f3e403eff3fbd403e403e3f3d3e403e3f3a3a36363030323132ff3631322c2c2c2422212322ff282826201a161a1a1615141612ffff1e1e1e1eff23222425a126a62aff3230ffff3a36342c2c2828282221232224ff221e1c1e1e171a1216151414ff181affff232424ff22ff272c2cff302e3132ff363032313230ffffff3e403e3f3cff3dbd3cbc4443c3482e31322c2c2c2c282224222123ff2424221e1e171a1414121615ff181aff1e1cff23ff222828ff27ff30ff363132303032ff3634ff3a3a362c2828262224201e1e1e161a1a1612161514ff1aff1eff2325a12224222123ff26a62a2c2cff32303132ff36363132303032ffff3aff403e3f3e3c403e3f3eff3ebe3e3f3e4040ff424444ff484848444444403e3f3e40ff3f3e403e3f3f3e403e3a3032313230ff3634302e31322c2c2c2221232224ff221e1a1514141216ff181a17ff1e1c1eff232424ff22282828ff272cffff36ff3a3a36363032313230ff36322826201e1e1a1a1416121615ff1a16ff1e1eff23222425a12221232224ff2826a62a2c2c2cff323031ffffffff3fbdff46443d3e403e3f3132303032ff36323031322c2c2224201a1a1615141612ff1a16ff1e1e1e1eff2325a12224222123ff28282626a62a2cffff3636ff3a31322c2424221e1c1e1e1216151414ff181a171affff23ff222828282422212322ffff272c2c2cff302eff363230303231ff3634ff3a3aff3e403e3f3c3e403e3fff3dbd3cbc403e3f3e36363230303231ff363031322c282624201e1e1e1416121615ff1a161a1aff1eff232225a12422212322ff2826a62a2c2cff32ffff3a363432282422212322ff24221e1e181a171a1414121615ffff1e1cff2324ff222828ff272c2c2c2cff302e31ff363030323132ffff3a3aff403e3f3e3c41bd3ebe4244ff4248484848443c3e403e3fff403e3f3d3eff4244ff48484848443f3e403e3f3f3e403e3631322c2c2c26201e1a161a1a1216151416ffff1e1e1eff23222425a12221232224ff282826a62aff3230ff36363032313230ffff3a363032313230ff3634302e31322c2221232224ff221a171a1412161514ff18ff1e1c1e1eff232424ff22282828ff272c2c2cffffff3a3affff3fbd403e3f3d3e403e3f3a363032313230ff36322c2c2828261e1e1e1e1a1a1514161216ff1a16ffff2322242025a12123222422ff26a62a2cff323031ff36ff3a34302e313228282123222422ff1c1e1e1a1615141412ff181a17ff1eff23242422ff2228ff272c2c2c2cffff363231323030ff36ff3aff3e403e3f3c3eff3dbd3cbc444443c348484848443f3e403e3eff403e3f3f3eff4444ff44443f3e36363030323132ff3631322c2c2c201e1a1615141612ff1a161aff1e1e1eff23222425a12221232224ff28282626a62aff3230ffff3a36342c2c221216151414ff181a171aff1e1c1e1eff232424ff222828282123222422ffff272c2cff302e3132ff363032313230ffff3a3aff403e3f3e3a403eff3ebe40403e3f3eff42ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand066 : SeedCover 268750000000 269791666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=3)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 378
      0x4848443f3e40403eff403e3f3f3eff3f4444ff44443f3e3c403eff40403e3f3eff42ff4848484644443f3d3e403e3f3d3e403e3f3c3e403eff3cbc3dbd3c403e3f3e413ebe4244443f3c3e403eff3c403e3f3dff42ff42c24848484844443f3c3e403eff3e403e3f3dff42ff4848484844443f3c3e403eff3e403e3f3dff4444443f3f3e403eff3f403e403e3f3d3e403e3f3d3e403e3f3cff3cbc3dbd44ff43c3483c403e3f3e3ebe3e3f3e4040ff424444ff484848444444403e3f3e40ff3f3e403e3fff3fff46443d3e403e3f3d3e403e3f3c3e403e3fff3cbc3dbd403e3f3e3c413ebe4244443c3e403e3fff403e3f3d3cff4244ff42c248484848443c3e403e3fff403e3f3d3eff4244ff48484848443c3e403e3fff403e3f3d3eff4444443f3e403e3fff3f3e403e3f3d3e403e3f3d3e403e3f3c3eff3cbc3dbd4444ff43c348484848443f3e40403eff403e3f3f3eff4444ff44443f3e3a403e3ebe40403e3f3eff42ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand067 : SeedCover 269791666666 270833333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=6)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 442
      0x4848443f3e40403eff403e3f3f3eff3f4444ff44443f3e3c403eff40403e3f3eff42ff4848484844443f3d3e403e3f3d3e403e3f3c3e403eff3cbc3dbd3c403e3f3a3a3636323631322e3030ffff3a3a3ebe413ebe4244443f3c3e403eff3c403e3f3dff42ff42c24848484844443f3c3e403eff3e403e3f3dff42ff4848484844443f3c3e403eff3e403e3f3dff4444443f3a383a343031322f30ff363336ff3aff3f3e403eff3f403e403e3f3d3e403e3f3d3e403e3f3cff3cbc3dbd44ff43c3483c403e3f3e3ebe3e3f3e4040ff424444ff484848444444403e3f3e40ff3f3e403e3fff3fff48443d3e403e3f3d3e403e3f3c3e403e3fff3cbc3dbd403e3f3a363236322e303031ff36ff3a3a3a3ebe3c413ebe4244443c3e403e3fff403e3f3d3cff4244ff42c248484848443c3e403e3fff403e3f3d3eff4244ff48484848443c3e403e3fff403e3f3d3eff444444383a31322f3030ff36333634ff3a3aff3f3e403e3fff3f40403e3f3d3e403e3f3d3e403e3f3c3eff3cbc3dbd4444ff43c348484848443f3e40403eff403e3f3f3eff4444ff44443f3e3c403e3ebe40403e3f3eff42ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand068 : SeedCover 270833333333 271875000000 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 758
      0x4848443f3e40403eff403e3f3f3eff4444ff44443f3a36322826252224222123ff28ff2a2c2c2cff323031ff30362f30303132ff36ff3a3a3a3ebe3c403eff40403e3f3eff42ff4848484844443f3d3e403e3f3d3e403e3f3c3e403eff3cbc3dbd3c403e3f3a3a36363031322a2c2c2c2221232224ff28282625ffff32ff323631322f303031322e3030ff2fafff3a3a3ebe41bd4244443f3c3e403eff3c403e3f3a3a3636323631322e3030ffff3a3aff3dff42ff42c24848484844443f3c3e403eff3e403e3f3dff44ff4848484844443f3a383a343031322f30ff363336ff3a3cbc3e403eff3e403e3f3dff4444443f3a383a343031322f303031322f30ff2eae3631322c2123222422ff24282828ff2c2c2cff302e33af36ff3aff3f3e403eff403e403e3f3d3e403e3f3d3e403e3f3cff3cbc3dbd44ff43c3483c403e3f3a3a3a3031322f30ff36363031322c2c2221232224ff28282625ff2a2cff32ff3036ff3a3ebeff3e3f3e4040ff424444ff484848444444403e3f3e40ff3a36322c2c242828282224222123ffff2c2cff302e3133af3634322f303031ffff3a3a38ff3f3e403e3fffff48443d3e403e3f3d3e403e3f3c3e403e3fff3cbc3dbd403e3f3a3631322c2c2c282826252322242221ffff2aff3230ff3236322f303031322e303031ff2faf36ff3a3a3a3ebe3c41bd4244443c3e403e3fff403e3f3a363236322e303031ff36ff3a3a3aff3d3cff4244ff42c248484848443c3e403e3fff403e3f3d3eff4444ff4848484844383a31322f3030ff36333634ff3a3a3cbc3e403e3fff403e3f3d3eff444444383a31322f303031322f3030ff2eae3632242828282224222123ffff2c2c2c2cff302e3133af3634ff3a3aff3f3e403e3fff40403e3f3d3e403e3f3d3e403e3f3c3eff3cbc3dbd4444ff43c348484848443f3e40403eff403e3f3a383a34303031322fff362e31322c2c2c2c282221232224ff242828ffff3033af36ff3aff3f3eff4444ff44443f3e3c403eff40403e3f3eff42ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand069 : SeedCover 271875000000 272916666666 :=
  SeedCover.of_band (by decide) (A:=38) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1036
      0x4848443f3e40403eff403e3f3a383a34303031322fff362e31322c2c2c2c282220232224ff242828ffff30ff3634b43aff3eff4444ff44443f3a36322826252224222023ff2826a62a2c2c2cff323031ff30362f30303132ff3635b53a3a3aff3c403eff40403e3f3eff42ff4848484844443f3d3e403e3f3d3e403e3f3c3e403eff3cbc3dbd3c403e3f3a3a36363031322a2c2c2c2220232224ff28282625ffff32ff3631322f3030ff36363031322a2c2c2c2220232224ff2828262526a6ff32ff323631322f303031322e3030ff2fafff35b53a3aff41bd4244443f3c3e403eff3c403e3f3a3a3636323631322e3030ffff3a3aff3dff42ff42c24848484844443f3c3e403eff3e403e3f3dff44ff4848484844443f3a383a343031322f30ff363336ff3a3cbc3e403eff3e403e3f3dff4444443f3a383a343031322f303031322f30ff2eae3631322c2023222422ff24282828ff272c2c2cff302e33af36343031322f30ff3631322c2023222422ff24282828ff2c2c2cff302eff36ff34b43aff3e403e3c3f3e4040ff40c03e403e3f3d3e403e3f3d3e403e3f3cff3cbc3dbd44ff43c3483c403e3f3a3a3a3031322f30ff36363031322c2c2220232224ff28282625ff2a2cff32ff363031322f30ff36363031322c2c2220232224ff2828262526a62a2cff32ff3036ff35b53affff3e3f3e4040ff424444ff484848444444403e3f3e40ff3a36322c2c242828282224222023ffff272c2cff302e3133af3634322f303031ff36322c2c242828282224222023ffff2c2cff302e31ff3634322f303031ffff34b43a3a38ff3e403e3fffff48443d3e403e3f3d3e403e3f3c3e403e3fff3cbc3dbd403e3f3e40403e3f3a3631322c2c2c282826252322242220ffff2aff3230ff36322f303031ff363631322c2c2c282826252322242220ff26a62aff3230ff3236322f303031322e303031ff2faf36ff35b53a3a3aff3cff41bd4244443c3e403e3fff403e3f3a363236322e303031ff36ff3a3a3aff3d3cff4244ff42c248484848443c3e403e3fff403e3f3d3eff4444ff4848484844383a31322f3030ff36333634ff3a3a3cbc3e403e3fff403e3f3d3eff444444383a31322f303031322f3030ff2eae3632242828282224222023ffff272c2c2c2cff302e3133af363431322f3030ff3632242828282224222023ffff2c2c2c2cff302e31ff3634ff34b43a3aff3e403e3fff40403e3f3d3e403e3f3d3e403e3f3c3eff3cbc3dbd4444ff43c348484848443f3e40403eff403e3f3a383a34303031322fff362e31322c2c2c2c282220232224ff242828ff27ff3033af36ff343aff3eff4444ff44443f3a36322826252224222023ff28ff2a2c2c2cff323031ff362f30303132ff36ff353a3a3aff3c403eff40403e3f3eff42ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand070 : SeedCover 272916666666 273958333333 :=
  SeedCover.of_band (by decide) (A:=38) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 784
      0x4848443f3e40403eff403e3f3a383a34303031322fff362e31322c2c2c2c27ff30ff3634b43aff3eff4444ff44443f3a3630362f30303132ff3635b53a3a3aff3c403eff40403e3f3eff42ff4848484844443f3d3e403e3f3d3e403e3f3c3e403eff3cbc3dbd3c403e3f3a3a36363031322a2c2c2c26ff32ff3631322f3030ff3636323631322f3030ffff35b53a3aff41bd4244443f3c3e403eff3e403e3f3a3a3636323631322e3030ffff3a3aff3dff42ff42c24848484844443f3c3e403eff3e403e3f3dff44ff4848484844443f3a383a343031322f30ff363336ff3a3cbc3e403eff3e403e3f3dff4444443f3a383a343031322f30ff363336343031322f30ff3631322c272c2c2cff302eff36ff34b43aff3e403e3c3f3e4040ff40c03e403e3f3d3e403e3f3d3e403e3f3a3a383a36342f30303132ff3633ff3cbcff3cbc3dbd44ff43c3483c403e3f3a3a3a3031322f30ff36363031322c2c262a2cff32ff363031322f30ff36363036ff35b53affff3e3f3e4040ff424444ff484848444444403e3f3e40ff3a36333634322f303031ff36322c2c272c2cff302e31ff3634322f303031ffff34b43a3a38ff3e403e3fffff48443236303031322eff3636ff3a3a3a3aff3d3e403e3f3d3e403e3f3c3e403e3fff3cbc3dbd403e3f3e40403e3f3a3631322c2c2c262aff3230ff36322f303031ff36363236322f303031ff36ff35b53a3a3aff3cff41bd4244443c3e403e3fff403e3f3a363236322e303031ff36ff3a3a3aff3d3eff4244ff42c248484848443c3e403e3fff403e3f3d3eff4444ff4848484844383a31322f3030ff36333634ff3a3a3cbc3e403e3fff403e3f3d3eff444444383a31322f3030ff3633363431322f3030ff3632272c2c2c2cff302e31ff3634ff34b43a3aff3e403e3fff40403e3f3d3e403e3f3d3e403e3f3c3eff3cbc3dbd4444ff43c348484848443f3e40403eff403e3f3a383a34303031322fff363336ff343aff3eff4444ff44443f3a3632262a2c2c2cff323031ff362f30303132ff36ff353a3a3aff3c403eff40403e3f3eff42ff4848ff4aca47c746c64dc74ccc47c746c64bc7) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand071 : SeedCover 273958333333 275000000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 894
      0x3c3e3a3a3a3a36303232312c2a2c28262022222324ff2825ff2cffff30312f303230ff3636ff35ff403fff42443f403e3e40ff44ff4844443a3a383230312c2c2c282824282420242223ffff2cff2e33af3436362f30323031ff34b43aff403f3e40ff443e3e403f40ffff48484848483230312e3032ff363636ff3a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3e403f403e3a3a3a312c2c2a2c282528262222232420ffffff303232ff303230312f30ff363636323230312f30ff363636ff35b53aff403f3cff41bd443c403f3e3eff42443e3a3a3a323230312f303230312e30ff2faf363636ff3aff3d403f3eff44ff42c2484848483c403f3e3eff44443e3d403f3eff44ff4848484838312f303230312f303230ff2eae33343636ff3a3a3a3cbc403f3e3eff44443e3d403f3eff4438312f303230ff33343636312f303230ff3230312c2c282824282420242223ffff2c2cff2e33af343636ff34b43a3a3aff403f3e40ff4044443e3d403f3e3e3c403f3eff3dbd44ff43c34848443f3c3e363636282528262420222223ffff2c2c2a2cff30323231ff3030312f3032ffff353a3a3a3aff40ff4244403f403e3effff483f403e3e40ff4444403a3a3a3830312f3032ff2e3230312c2c2c2c2223242024ff28282428ffff33af34363634b4ff403f3eff44ff4848443f3e3e3d403f3e3e3d40ff3cbc4244403f3c3e3a3a3a363636312a2c2223242022ff28252826ff2c2cff303232ff303230312f30ff363636323230312f30ffff35b53aff41bd443f3e3e3c40ff4244403f3e3e3a3a3a363636323230312f303230312e30ff2fafff3aff3dffff42c248484848443f3e3e3c40ff4444403f3e3e3dffff48484848443f3e3e38343636312f303230312f303230ff2eae33ff3a3a3a3cbc40ff4444403f3e3e3dff443f3e4038343636312f303230ff33343636312f303230ff3230312024222324ff28282428ff2c2c2c2cff2e33afff34b43a3a3aff403c3e403f40ff40c04444403f3e3e3d403f3e3e3a3a3a3834363630312f3032ff33ff3cbcff3dbdff43c348484848483e3e403f40ff44403f3c3e3a303230312fff363636312c2223242022ff28252826ff2c2c2aff303232ff30ff353a3a3affff4244ff4844403f403e3eff44443e4036363230312f30ff2c24282422232420ff2828ff2c2c2cff2e32303133af3434b43a3a3a38ff403fffff4ec74ccc47c746c64bc74aca47c746c64dc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand072 : SeedCover 275000000000 276041666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 822
      0x4848482c2c241a1a1a1616141315ff161410090c0807060805ff0c0cff101010ff1516ffff1e1e1e1eff222223ff28282223242124ff28ff2c2cff3032323132b230312f303232312e3032ff2faf363636ff3a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3e403f403e3a3a3a303230312f30ff363636323230312f30ff363636ff35b53aff403f3cff41bd443c403f3e3e3dbd44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c0608050807ffff10ff1516ff1a1a1affff2222ff28282422232421ffffff30323232b23230312f303232312e30ff2faf363636ff3aff3d403f3eff44ff42c24848484838312f303230312f303230ff2eae3230312c2c2828242223241c1e1e1e1412151416ff1a1a18161010100c080c0c0706080408ffff10ff151416ffffffff28241e222223ffff2c2cff32ff33343636ff3a3a3a3cbc403f3e3eff44443e3d403f3eff3c4438312f303230ff33343636312f303230ff33343636ff34b43a3a3aff403f3e40ff4044443e3d403f3e3e3c403f3eff3dbd44ff43c34848443f3e3e3d403f3e3e3d40ff3cbc4244403f3c3e3a3a3a363636303230312f30ff363636323230312f30ffff35b53aff41bd443f3e3e3c403dbd4444403f3e3e3a3a3a363636312c2c2223242124ff28161614100805080706ff0c0c090cff101010ff15ff1a1a1a1616141315ffff1e1e1e1eff22222324ff2828ff2c2cff30323232b23230312f303232312e30ff2fafff3aff3dffff42c248484848443f3e3e38343636312f303230312f303230ff2eae3230311e22222324ff282823241a1a181616100608040807ff0c080c0cff101010ff1514ff1412151416ffff1c1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3a3cbc40ff4444403f3e3e3dff3c443f3e4038343636312f303230ff33343636312f303230ff33ff34b43a3a3aff403c3e403f40ff40c04444403f3e3e3d403f3e3e3a3a3a3834363630312f303230312f3032ff2eae323230312c2c28241e222223ff28282223241c1e1e1e16161010100c0c0408070608ff0c08ff10ff1514ff1412151416ff1a1a18ffff24ffff2c2cffff33ff3cbcff3dbdff43c34848484e4ccc4746c64b4aca4746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand073 : SeedCover 276041666666 277083333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1702
      0x4848482c2c241a1a1a1616141315ff161410090c0807060805ff060c0cff101010ff1516ffff1e1e1e1eff222223ff28282223242124ff28ff2c2cff3032323132b230312f303232312c222423241e1e1a1a1a1514161410ff1616141315ffff1e1eff22a22826241e1614101010090c0608050807ff0c0cff10ff1516ff1a1a1a1614131516ffff1e1e1eff222223ff28ff2c2c2a2eae3032ff2faf363636ff3a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312c2c2a2c2823241e1e1e1e1416141015ff1614131516ff1a1a1affff2224ff2826222223241e1e1a1413151616ff101010090c0805080706ff060c0cff10ff15161614ff1a1aff1e1effffffff303232ff3230312c28242223241412151616ff1315161614ff1a1a1aff1e1e1e1effff28241e1e1614121516ff1a1a181616100c0c040807060809870c08ff101010ff1514ffff1c1eff242223ff28ff2c2c2cff30ff363636ff3a3ebe403f403e3a3a3a323230312f30ff363636323230312f30ff363636ff35b53aff403f3cff41bd443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c0608050807ff06ff10ff1516ff1a1a1affff2222ff28282422232421ffffff30323232b23230312f303232312c2a2c281e1e1a1514161410ff1616141315ff1a1aff1e1eff2224232422a2282623241a1a1614131516ff140805080706ff0c0c090cff10101010ff151616ff1aff1e1e1e1eff2222ffff2c2eae30ff2faf363636ff3aff3d403f3eff44ff42c2484848483c403f3e3eff44443e3d403f3eff44ff4848484838312c2c2c2828241e1e1315161614ff1a1a1a1215161614ffff1e1eff242223ff23282223241e1e1e1a1a181616100c080c0c0408070608ffff101010ff1514ff1412151616ffff1cff24ffff2cff2f303230312f303230ff2eae3230312c2c2828242223241c1e1e1e1412151616ff1a1a18161010100c080c0c07060804080987ff10ff151416ffffffff282420222223ffff2c2cff32ff33343636ff3a3a3a3cbc403f3e3eff44443e3d403f3e3e3d403f3eff3cbc4438312f303230ff33343636312f303230ff33343636ff34b43a3a3aff403f3e40ff4044443e3d403f3e3e3c403f3eff3dbd44ff43c34848443f3e3e3d403f3e3e3d40ff3cbc4244403f3c3e3a3a3a363636323230312f30ff363636323230312f30ffff35b53aff41bd443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff28161614100805080706ff060c0c090cff101010ff15ff1a1a1a1616141315ffff1e1e1e1eff22222324ff2828ff2c2cff30323232b23230312f303232312c241e1616141315ff16141010100807060805ff0c0c090cff10ff1516ff1a1a1aff1e1e1eff222223ff282423241e1e1516161413ff1a1a1a1514161410ffff1e1eff2222a22826ff2c2c2a2eae30ff2fafff3aff3dffff42c248484848443f3e3e3c40ff4444403f3e3e3dffff48484848443f3e3e38343636312c23241c1e1e1e18141616101010100c080c0c0706080408ffffff15ff1614121516ff1a1affff2422ff2828242223241e1e1a1a1412151616ff1315161614ff1aff1e1effff2328ff2c2c2cff2f303230312f303230ff2eae3230312022222324ff282823241a1a18161610060804080709870c080c0cff101010ff1514ff1412151616ffff1c1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3a3cbc40ff4444403f3e3e3d403f3e3e3dff3cbc443f3e4038343636312f303230ff33343636312f303230ff33ff34b43a3a3aff403e3e403a363636312c2a2c262223241e1e1614101010090c0807060805ff060c0cff10ff1516ff1a1a1a1614131516ffff1e1eff22ff281e1e1e1e1a1a1a1516161412ff1616141315ffffff22242324ff28ff2cff303232ff3230311e1e1a1815141616100c0c070608040809870c08ff101010ffff1616141215ff1aff1c1eff24222324ff282823241a1a1a1614121516ff1413151616ffff1e1e1e1eff2422ff28ff2c2c2c2cff30ffff3a3a3aff3f40ff40c04444403f3e3e3d403f3e3e3a3a3a3834363630312c2c2c282223241e1e1e1614121516ff1a1a181616100c0c0608040807ff0c08ff101010ff1514ffff1cff24ff28281e1e1412151616ff1315161614ff1a1a1aff1e1eff24222324ff23ff2cff2f303230312f3032ff2eae323230312c2c282420222223ff28282223241c1e1e1e16161010100c0c040807060809870c08ff10ff1514ff1412151616ff1a1a18ffff24ffff2c2cffff33ff3cbcff3dbdff43c34848484e4ccc46c647c74b4aca46c647c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand074 : SeedCover 277083333333 278125000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1950
      0x4848482c2c241a1a1a1616141315ff161410090c0807060805ff0c0cff101010ff1516ff1a1a1a1616141315ff161410090c0807060805ff060c0cff101010ff1516ffff19991e1e1e1eff222223ff28282223242124ff28ff2c2cff3032323132b232312f303232312c222423241e1e1a1a1a151616141217931616141315ffff1e1eff22a22826241e1614101010090c0608050807ff060c0cff10ff1516ff1a1a1a1614131516ff19991e1e1eff222223ff28ff2c2c2a2eae3032ff2faf363636ff3a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312f303232312c2c2a2c2823241e1e1e1e161614121517931614131516ff1a1a1affff222422a22826222223241e1e1a1413151616ff101010090c0805080706ff060c0cff10ff15161614ff1a1a19991e1effffff2eae303232ff2faf3230312c2824222324141215161617931315161614ff1a1a1aff1e1e1e1effff282421242223241e1e1614121516ff1a1a181616100c0c040807060809870c08ff101010ff1514ffff1c1eff242223ff21a128ff2c2c2cff30ff363636ff3a3ebe403f403e3a3a3a323230312f30ff363636323230312f30ff363636ff35b53aff403f3cff41bd443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c0608050807ffff10ff1516ff1a1a1a1616141315ff16141010100c0c090c0608050807ff06ff10ff1516ff1a1a1aff1999ff2222ff28282422232421ffffff30323232b23232312f303232312c2a2c281e1e1a151616141217931616141315ff1a1aff1e1eff2224232422a2282623241a1a1614131516ff140805080706ff060c0c090cff10101010ff151616ff1a19991e1e1e1eff2222ffff2c2eae30ff2faf363636ff3aff3d403f3eff44ff42c2484848483c403f3e3eff44443e3d403f3eff44ff4848484838312c2c2c2828241e1e1315161614ff141a1a1a1215161614ffff1e1eff242223ff23282223241e1e1e1a1a181616100c080c0c04080706080987ff101010ff1514ff1412151616ffff181cff24ffff2cff2f303230312f303230ff2eae3230312c2c2828242223241e1e1e1e1412151616ff1a1a18161010100c080c0c07060804080987ff10ff151416ff1412151616ff1a1a18161010100c080c0c0706080408ffff10ff151416ffff1898ffff282420222223ffff2c2cff32ff33343636ff3a3a3a3cbc403f3e40ff44443e3d403f3e3e3d403f3eff3cbc4438312f303230ff33343636312f303230ff33343636ff34b43a3a3aff403f3e40ff4044443e3d403f3e3e3c403f3eff3dbd44ff43c34848443f3e3e3d403f3e3e3d40ff3cbc4244403f3c3e3a3a3a363636323230312f30ff363636323230312f30ffff35b53aff41bd443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff28161614100805080706ff0c0c090cff101010ff15ff1a1a1a1616141315ff161614100805080706ff060c0c090cff101010ff15ff1a1a1a1616141315ffff19991e1e1e1eff22222324ff2828ff2c2cff30323232b23232312f303232312c241e1616141315ff16141010100807060805ff060c0c090cff10ff1516ff1a1a1a19991e1e1eff222223ff282423241e1e1516161413ff1a1a1a15161614121793ff1e1eff2222a22826ff2c2c2a2eae30ff2fafff3aff3dffff42c248484848443f3e3e3c40ff4444403f3e3e3dffff48484848443f3e4038343636312c23241c1e1e1e18141616101010100c080c0c07060804080987ffff15ff1614121516ff1a1aff18ff2422ff2828242223241e1e1a1a1412151616ff1315161614ff141aff1e1effff2328ff2c2c2cff2f303230312f303230ff2eae3230312022222324ff282823241a1a18161610060804080709870c080c0cff101010ff1514ff1412151616ff1a1a181616100608040807ff0c080c0cff101010ff1514ff1412151616ffff18981e1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3a3cbc40ff4444403f3e3e3d403f3e3e3dff3cbc443f3e4038343636312f303230ff33343636312f303230ff33ff34b43a3a3aff403e3e403a363636312c2a2c262223241e1e1614101010090c0807060805ff080c0cff10ff1516ff1a1a1a1614131516ffff1e1eff222223241e22ff20a0281e1e1e1e1a1a1a1516161412ff1616141315ff14ffff22242324ff28ff2cff303232ff3230311e1e1a1815141616100c0c070608040809870c08ff101010ffff1616141215ff1aff181c1eff24222324ff282823241a1a1a1614121516ff1413151616ff14ff1e1e1e1eff2422ff2328ff2c2c2c2cff2f303230312f30ff2eaeff3a3a3aff3f40ff40c04444403f3e3e3d403f3e403a3a3a3834363630312c2c2c282223241e1e1e1614121516ff1a1a181616100c0c060804080709870c08ff101010ff1514ffff181cff24ff28281e1e1412151616ff1315161614ff141a1a1aff1e1eff24222324ff23ff2cff2f303230312f3032ff2eae323230312c2c282420222223ff28282223241e1e1e1e16161010100c0c040807060809870c08ff10ff1514ff1412151616ff1a1a1816161010100c0c0408070608ff0c08ff10ff1514ff1412151616ff1a1a18ff1898ff24ffff2c2cffff33ff3cbcff3dbdff43c34848484e4ccc46c647c74b4aca46c647c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand075 : SeedCover 278125000000 279166666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 2992
      0x4848482c2c241a1a1a1616141315ff161410090c0807060805ff0c0cff101010ff1516ff1a1a1a1616141315ff161410090c080c0cff101010ff1516ffff19991e1e1e1eff222223241c22222325a120a028282223242124ff28ff2c2cff3032323132b23132312f303232312c222423241e1e1a1a1a151616141217931616141315ffff1e1eff22a22826241e1614101010090c0608050807ff0c0cff10ff1516ff1a1a1a1614131516ff1614101010090c080c0cff10ff1516ff1a1a1a1614131516ffff19991e1e1eff222223ff28ff2c2c2aff3032ff2faf36363635b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312e303232ff3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff28ff2c2c2cff30ff363636ff3a3a3a3a312f303232312c2c2a2c2823241e1e1e1e161614121517931614131516ff1a1a1affff222422a22826222223241e1e1a1413151616ff101010090c0805080706ff0c0cff10ff15161614ff1a1a1a1413151616ff101010090c080c0cff10ff15161614ff1a1aff19991e1eff222223241eff20a0ffff303232ff2faf3230312c2824222324141215161617931315161614ff141a1a1aff1e1e1e1effff282421242223241e1e1614121516ff1a1a181616100c0c090c08ff101010ff1514ffff181c1eff242223ff21a128ff2c2c2cff30ff363636ff3a3ebe38b8403f403e3a3a3a323230312e30ff363636ff353aff403f3cff41bd443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c0608050807ffff10ff1516ff1a1a1a1616141315ff16141010100c0c090c08ff10ff1516ff1a1a1aff1999ff222225a128282422232421ffffff30323232b23232312f303232312c2a2c281e1e1a151616141217931616141315ff1a1aff1e1eff2224232422a2282623241a1a1614131516ff140805080706ff0c0c090cff10101010ff151616ff1a1a1a1614131516ff14060c0c090cff10101010ff151616ff1aff19991e1e1e1eff2222ffff2cff30ff2faf363636ff3aff403f3eff44ff42c24848484838312c2c2c2828241e1e1315161614ff1a1a1a1215161614ffff1e1eff242223ff282223241e1e1e1a1a181616100c080c0c09ff101010ff1514ff1412151616ffff1cff24ffff2cff303230ff3230312c2c28282422232421ff2128241e222223ffff2c2cff3230b0343636ff3a3a3a3cbc403f3e3eff44443e3a3a3a312c2c2c2c2823241c222220a028282422232421ffffff303232ff313232312c2a2c281e1e1a1516161412ff1616141315ff1a1aff1e1eff22242324ff282623241a1a1614131516ff14080c0c090cff10101010ff151616ff1aff1e1e1e1eff2222ffff2cff30ff363636ff3aff3d403f3eff44ff4848484838312c2c2c2828241e1e1315161614ff161a1a1a1215161614ffff1e1eff242223ff23282223241e1e1e1a1a181616100c080c0c09ff101010ff1514ff1412151616ff1a1a181616100c080c0c0408070608ffff101010ff1514ff1412151616ffff18981eff24ffff2cff303230312e303230ff2eae3230312c2c2828242223241e1e1e1e1412151616ff1a1a18161010100c080c0c09ff10ff151416ff1412151616ff1a1a18161010100c080c0c0706080408ffff10ff151416ffff1898ffff22282420222223ffff2c2cff32ff33343636ff3a3a3aff403f3e40ff44443e3d403f3e3e3d403f3eff3cbc4438312e303230ff3334363634b43a3a3aff403f3e403a31261e1e1a1614131516ff14090c060c0cff10101010ff151616ff1a1a19991e1eff22222324ff2823241e1e1e171616141315ff1a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312c2c2828242223241e1e1e1e1413151616ff1a1a1a1412151616ffffffff282421242223241e1616141215ff1a1a181416161010100c090c080cff10ff15ffff1c1e1eff242223ff21a1ff2c2cff30ff363636ff3a3a3aff403c3e40ff40c044443e3d403f3e3e3c403f3eff3dbd44ff43c34848443f3e3e3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312a2c2223241e1e1e14100c090c080cff101010ff151616ff1a1a1a1413151616ffff1eff222223241e22ff20a0281616141315ff1a1a1a1616141215ffff1e1e1e1eff22242324ff2826ff2c2cff303232ff3230312c2c2c2c2823241e1a1a1a1412151616ff14ff1e1e1eff2422ff28242223241e1e1a18141616101010100c0c090c08ffff15ff1614121516ff1aff181c1effff28ffff30ffff3aff403f3c3e3a3a3a363636323230312e30ffff353affff41bd443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff28161614100805080706ff0c0c090cff101010ff15ff1a1a1a1616141315ff16161410080c0c090cff101010ff15ff1a1a1a1616141315ffff19991e1e1e1eff2222232425a12828ff2c2cff30323232b23232312f303232312c241e1616141315ff16141010100807060805ff0c0c090cff10ff1516ff1a1a1a1616141315ff1614101010060c0c090cff10ff1516ff1a1a1aff19991e1e1eff222223ff282423241e1e1516161413ff1a1a1a15161614121793ff1e1eff2222a22826ff2c2c2aff30ff2fafff3affffff42c248484848443f3e3e38343636312c23241c1e1e1e18141616101010100c080c0c09ffff15ff1614121516ff1a1affff2422ff2828242223241e1e1a1a1412151616ff1315161614ff1aff1e1effff28ff2c2c2cff303230ff3230311e22222324ff28282324212422ff2128ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff4444403f3e3e3a3a3a363636312c2c2223242124ff281c2222232420a02828ff2c2cff303232ff313232312c241e1616141315ff1614101010080c0c090cff10ff1516ff1a1a1aff1e1e1eff222223ff282423241e1e1516161413ff1a1a1a1516161412ffff1e1eff22ff2826ff2c2c2aff30ffff3aff3dffff48484848443f3e4038343636312c23241e1e1e1e18141616101010100c080c0c09ffff15ff1614121516ff1a1a18141616101010100c080c0c0706080408ffffff15ff1614121516ff1a1aff1898ff2422ff2828242223241e1e1a1a1412151616ff1315161614ff161aff1e1effff2328ff2c2c2cff303230312e303230ff2eae3230312022222324ff282823241a1a18161610090c080c0cff101010ff1514ff1412151616ff1a1a181616100608040807ff0c080c0cff101010ff1514ff1412151616ffff18981e1e1e1eff2422ff2228ff2c2c2c2cff32ff33ff3a3a3aff40ff4444403f3e3e3d403f3e3e3dff3cbc443f3e4038343636312e303230ff3334b43a3a3aff403e3e403a363636312c2a2c262223241e1e1614101010090c080c0cff10ff1516ff1a1a1a1614131516ff19991e1eff222223242022ff20a0281e1e1e1e1a1a1a151616141217931616141315ff16ffff22242324ff28ff2cff303232ff32303121242223241e1e1a1815141616100c0c090c08ff101010ffff1616141215ff1a1a1815141616100c0c0706080408ff0c08ff101010ffff1616141215ff1aff18981e1eff24222324ff21a1282823241a1a1a1614121516ff1413151616ff16ff1e1e1e1eff2422ff2328ff2c2c2c2cff303230312c30ff2eaeff3a3a3a3a363636312c2a2c262223242022ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff2cff303232ff3230312c30ffff3a3a3aff39b93f40ff40c04444403f3e3e3d403f3e403a3a3a3834363630312c2c2c282223241e1e1e1614121516ff1a1a181616100c0c090c08ff101010ff1514ff1614121516ff1a1a181616100c0c0608040807ff0c08ff101010ff1514ffff18981eff24ff28281e1e1412151616ff1315161614ff161a1a1aff1e1eff24222324ff23ff2cff303230312e3032ff2eae323230312c2c282420222223ff282822232421242223241e1e1e1e16161010100c0c090c08ff10ff1514ff1412151616ff1a1a1816161010100c0c0408070608ff0c08ff10ff1514ff1412151616ff1a1a18ff1898ff24ff21a122ff2c2cff30b033ff343cbcff3dbdff43c34848484e4ccc46c647c74b4aca46c647c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand076 : SeedCover 279166666666 280208333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 3396
      0x4848483230312e3032ff3636362c2c241a1a1a1616141315ff161410090c0807060805ff060c0cff101010ff1516ff1a1a1a1616141315ff161410090c080c0cff101010ff1516ffff19991e1e1e1eff222223241e22222325a120a028282223242124ff28ff2c2cff3032323132b23132312f303232312c222423241e1e1a1a1a151616141217931616141315ff14ff1e1effff2826241e1614101010090c0608050807ff060c0cff10ff1516ff1a1a1a1614131516ff1614101010090c080c0cff10ff1516ff1a1a1a1614131516ffff19991e1e1eff222223241e222223ff20a028ff2c2c2aff3032ff2faf363636ff35b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312e303232ff3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff282824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff28ff27a72c2c2cff30ff363636ff3a3a3a3a312f303232312c2c2a2c2823241e1e1e1e161614121517931614131516ff141a1a1affff2224ff2826222223241e1e1a1413151616ff101010090c0805080706ff060c0cff10ff15161614ff1a1a1a1413151616ff101010090c080c0cff10ff15161614ff1a1aff19991e1eff222223241eff20a0ffff303232ff2faf3230312c2824222324141215161617931315161614ff141a1a1aff1e1e1e1effff282421242223241e1e1614121516ff1a1a181616100c0c090c08ff101010ff1514ff1614121516ff1a1a181616100c0c090c08ff101010ff1514ffff18981e1eff242223ff21a128ff2c2c2cff30ff363636ff3a3ebe38b8403f403e3a3a3a323230312e30ff363636ff3aff403f3cff3e41bd443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c0608050807ff06ff10ff1516ff1a1a1a1616141315ff16141010100c0c090c08ff10ff1516ff1a1a1aff1999ff222225a128282422232421ffffff30323232b23232312f303232312c2a2c281e1e1a171616141315ff1a1aff1e1eff22242324ff282623241a1a1614131516ff140805080706ff060c0c090cff10101010ff151616ff1a1a1a1614131516ff14060c0c090cff10101010ff151616ff1aff19991e1e1e1eff2222ffff2cff30ff2faf36363635b53aff403f3eff44ff42c24848484838312c2c2c2828241e1e1315161614ff141a1a1a12151616141793ff1e1eff242223ff2822232421242223241e1e1e1a1a181616100c080c0c09ff101010ff1514ff1412151616ffff1cff24ff21a1ff2cff303230ff3230312c2c28282422232421ff2128241e222223ffff2c2cff3230b0343636ff3a3a3a3cbc403f3e3eff44443e3a3a3a312c2c2c2c2823241e222220a028282422232421ffffff303232ff313232312c2a2c281e1e1a151616141217931616141315ff141a1aff1e1eff22242324ff282623241a1a1614131516ff14080c0c090cff10101010ff151616ff1aff1e1e1e1eff222223241e2222ff20a0ff2cff30ff363636ff3aff3d403f3eff44ff4848484838312c2c2c2828241e1e161a1a1a1215161614ffff1e1eff242223ff282223241e1e1e1a1a181616100c080c0c09ff101010ff1514ff1412151616ff1a1a1a1616100c080c0c04080706080987ff101010ff1514ff1412151616ffff18981eff24ffff2cff303230312e303230ff2eae3230312c2c2828242223241e1e1e1e1412151616ff1a1a18161010100c080c0c09ff10ff151416ff1412151616ff1a1a1a161010100c080c0c07060804080987ff10ff151416ffff1898ffff22282420242223ffff2c2cff32ff33343636ff343a3a3aff403f3e40ff44443e3d403f3e3e3d403f3eff3cbc4438312e303230ff33343636ff3a3a3aff403f3e403a31261e1e1a1614131516ff14090c060c0cff10101010ff151616ff1a1a1a1614131516ff14090c080c0cff10101010ff151616ff1a1aff19991e1eff22222324ff2823241e1e1e171616141315ff1a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312c2c2828242223241e1e1e1e1413151616ff141a1a1a14121516161793ffffff282421242223241e1616141215ff1a1a181416161010100c090c080cff10ff15ffff1c1e1eff242223ff21a1ff2c2cff30ff363636ff3a3a3aff403c3e40ff403fbd44443e3d403f3e3e3a3a3a383031282124222324ff21282823241e1a1a121516161417931516161413ff1aff1e1e1eff2422ffff2c2c2c2cff3032ff323230312c2c2c2c2223241e22ff28282124222324ff28ffff30b0343636ff3cbc403f3eff3dbd44ff43c34848443f3e3e36363628222223241eff28282421242223ffff2c2c2c2cff30323231ff3132312c2c2a2c23241e1e1e1a1215161614ff1516161413ff141a1aff1eff2224ff2826222223241e20a028ffff3032ffff3a3a3a3aff3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312a2c2223241e1e1e14100c090c080cff101010ff151616ff1a1a1a1413151616ffff1eff222223241e22ff20a0281616141315ff141a1a1a16161412151793ff1e1e1e1eff22242324ff2826ff2c2cff303232ff3230312c2c2c2c2823241e1a1a1a1412151616ff14ff1e1e1eff2422ff28242223241e1e1a18141616101010100c0c090c08ffff15ff1614121516ff1a1a18141616101010100c0c090c08ffff15ff1614121516ff1aff18981e1effff28ffff30ffff3aff403f3c3e3a3a3a363636323230312e30ffff3affff3e41bd443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff28161614100805080706ff060c0c090cff101010ff15ff1a1a1a1616141315ff16161410080c0c090cff101010ff15ff1a1a1a1616141315ffff19991e1e1e1eff2222232425a12828ff2c2cff30323232b23232312f303232312c241e1616141315ff16141010100807060805ff060c0c090cff10ff1516ff1a1a1a1616141315ff1614101010060c0c090cff10ff1516ff1a1a1aff19991e1e1eff222223ff282423241e1e1516161413ff1a1a1a17ff1e1eff22ff2826ff2c2c2aff30ff2faf35b53affffff42c248484848443f3e3e38343636312c232421242223241c1e1e1e18141616101010100c080c0c09ffff15ff1614121516ff1a1affff2422ff21a12828242223241e1e1a1a141215161617931315161614ff141aff1e1effff28ff2c2c2cff303230ff3230311e22222324ff28282324212422ff2128ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff4444403f3e3e3a3a3a363636312c2c2223242124ff281e2222232420a02828ff2c2cff303232ff313232312c241e1616141315ff1614101010080c0c090cff10ff1516ff1a1a1aff1e1e1eff222223241e222223ff20a0282423241e1e1516161413ff141a1a1a15161614121793ff1e1eff22ff2826ff2c2c2aff30ffff3aff3dffff48484848443f3e4038343636312c23241e1e1e1e18141616101010100c080c0c09ffff15ff1614121516ff1a1a1a141616101010100c080c0c07060804080987ffff15ff1614121516ff1a1aff1898ff2422ff2828242223241e1e1a1a1412151616ff161aff1e1effff28ff2c2c2cff303230312e303230ff2eae3230312024222324ff282823241a1a18161610090c080c0cff101010ff1514ff1412151616ff1a1a1a161610060804080709870c080c0cff101010ff1514ff1412151616ffff18981e1e1e1eff2422ff2228ff2c2c2c2cff32ff33ff343a3a3aff40ff4444403f3e3e3d403f3e3e3dff3cbc443f3e4038343636312e303230ff33ff3a3a3aff403e3e403a363636312c2a2c262223241e1e1614101010090c060c0cff10ff1516ff1a1a1a1614131516ff1614101010090c080c0cff10ff1516ff1a1a1a1614131516ffff19991e1eff222223242022ff20a0281e1e1e1e1a1a1a151616141217931616141315ff16ffff22242324ff28ff2cff303232ff32303121242223241e1e1a1815141616100c0c090c08ff101010ffff1616141215ff1a1a1a15141616100c0c070608040809870c08ff101010ffff1616141215ff1aff18981e1eff24222324ff21a1282823241a1a1a161412151617931413151616ff16ff1e1e1e1eff2422ff28ff2c2c2c2cff303230312c30ff2eaeff3a3a3a3a363636312c2c2c262223242022ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28262223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff26a62cff303232ff3230312e30ffff3a3a3aff39b93f40ff403fbd4444403f3e3e3d403f3e403a3a3a3834363630312c2c2c2822232421242223241e1e1e1614121516ff1a1a181616100c0c090c08ff101010ff1514ff1614121516ff1a1a1a1616100c0c060804080709870c08ff101010ff1514ffff18981eff24ff21a128281e1e141215161617931315161614ff161a1a1aff1e1eff24222324ffff2cff303230312e3032ff2eae323230312c2c282420242223ff282822232421242223241e1e1e1e16161010100c0c090c08ff10ff1514ff1412151616ff1a1a1816161010100c0c040807060809870c08ff10ff1514ff1412151616ff1a1a1aff1898ff24ff21a122ff2c2cff30b03334363630312e3032ff33ff34b43cbcff3dbdff43c34848484e4c49c746c647c74b4aca46c647c7484d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand077 : SeedCover 280208333333 281250000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 2632
      0x4848483232312e3032ff3636362c2c241a1a1a1616141315ff161410090c060c0cff101010ff1516ffff191e1e1e1eff222223241e22222325a120a028282223242124ff28ff2c2cff3032323132b23132312f303232312c222423241e1e1a1a1a151616141217931616141315ff14ff1e1effff2826241e1614101010090c060c0cff10ff1516ff1a1a1a1614131516ffff191e1e1eff222223241e222223ff20a028ff2c2c2aff3032ff2faf363636ff35b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312e303232ff3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff28ff272c2c2cff3033af363636ff3a3a3a3a312f303232312c2c2a2c2823241e1e1e1e161614121517931614131516ff141a1a1affff2224ff2826222223241e1e1a1413151616ff101010090c060c0cff10ff15161614ff1a1aff191e1eff222223241eff20a0ffff303232ff2faf3230312c2824222324141215161617931315161614ff141a1a1aff1e1e1e1effff282421242223241e1e1614121516ff1a1a181616100c0c090c08ff101010ff1514ff18981e1eff242223ff21a12827a72c2c2cff30ff363636ff3a3ebe38b8403f40ff3e41443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a323232312e30ff363636312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c06ff10ff1516ff1a1a1aff19ff222225a128282422232421ffffff30323232b23232312f303232312c2a2c281e1e1a171616141315ff1a1aff1e1eff22242324ff282623241a1a1614131516ff14060c0c090cff10101010ff151616ff1aff1e1e1e1eff2222ffff2cff30ff2faf363636ff35b53aff403f3eff44ff42c24848484838312c2c2c2828241e1e1315161614ff141a1a1a12151616141793ff1e1eff242223ff2822232421242223241e1e1e181eff24ff21a1ff2cff303230ff3230312c2c28282422232421ff21282420222223ffff2c2cff3230b0343636ff3a3a3a3cbc403f3e40ff44443e3a3a3a312c2c2c2c2823241e222220a028282422232421ffffff303232ff313232312c2a2c281e1e1a151616141217931616141315ff141a1aff1e1eff22242324ff28262324191e1e1e1eff222223241e2222ff20a0ff2cff30ff363636ff3aff3d403f3eff44ff4848484838312c2c2c2828241e1e161a1a1a1215161614ffff1e1eff242223ff282223241e1e1e1a1a1a1616100c080c0c09ff101010ff1514ff1412151616ffff1eff24ffff2cff303230312e303230ff2eae3230312c2c2828242223241e1e1e1e1412151616ff1a1a1a161010100c080c0c09ff10ff151416ff1898ffff24282420242223ffff2c2cff32ff33343636312e303230ff33343636ff34b43a3a3aff403f3e40ff44443e3d403f3e3e3d403f3eff3cbc443a31261e1e1a1614131516ff14090c060c0cff10101010ff151616ff1a1aff191e1eff222223241e22222324ff20a02823241e1e1e171616141315ff141a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312c2c2828242223241e1e1e1e1413151616ff141a1a1a14121516161793ffffff282421242223241e181e1e1eff242223ff21a1ff2c2cff30ff363636ff3a3a3aff403c3e40403fbd44443e3d403f3e403a3a3a3830312821242223241e1e1e181cff24222324ff21a1282823241e1a1a121516161417931516161413ff141aff1e1e1eff2422ffff2c2c2c2cff3032ff323230312c2c2c2c2223242022ff28282124222324ff28ffff30b0343636ff3cbc403f3eff3dbd44ff43c34848443f3e3e36363628222223241eff28282421242223ffff2c2c2c2cff30323231ff3132312c2c2a2c23241e1e1e1a121516161417931516161413ff141a1aff1eff2224ff2826222223241e191e1e1eff222223241eff20a028ffff3032ffff3a3a3a3aff3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312a2c2223241e1e1e191eff222223241e22ff20a0281616141315ff141a1a1a16161412151793ff1e1e1e1eff22242324ff2826ff2c2cff303232ff3230312c2c2c2c2823241e1a1a1a1412151616179314ff1e1e1eff2422ff282422232421242223241e1e1a18141616101010100c0c090c08ffff15ff1614121516ff1a18981e1effff21a128ffff30ffff3affff3e41443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636323232312e30ff363636312c2c2223242124ff2816161410060c0c090cff101010ff15ff1a1a1a1616141315ffff191e1e1e1eff2222232425a12828ff2c2cff30323232b23232312f303232312c241e1616141315ff1614101010060c0c090cff10ff1516ff1a1a1aff1e1e1eff222223ff282423241e1e1516161413ff1a1a1a17ff1e1eff22ff2826ff2c2c2aff30ff2fafff35b53affffff42c248484848443f3e4038343636312c232421242223241e1e1e1e18ff2422ff21a12828242223241e1e1a1a141215161617931315161614ff141aff1e1effff28ff2c2c2cff303230ff3230312022222324ff28282324212422ff2128ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff4444403f3e3e3a3a3a363636312c2c2223242124ff281e2222232420a02828ff2c2cff303232ff313232312c241e191e1e1eff222223241e222223ff20a0282423241e1e1516161413ff141a1a1a15161614121793ff1e1eff22ff2826ff2c2c2aff30ffff3aff3dffff48484848443f3e4038343636312c23241e1e1e1e1a141616101010100c080c0c09ffff15ff1614121516ff1a1affff2422ff2828242223241e1e1a1a1412151616ff161aff1e1effff28ff2c2c2cff303230312e303230ff2eae3230312024222324ff282823241a1a1a161610090c080c0cff101010ff1514ff1412151616ff18981e1e1e1eff2422ff2428ff2c2c2c2cff32ff33343636312e303230ff33ff34b43a3a3aff40ff4444403f3e3e3d403f3e3e3dff3cbc443e3e403a363636312c2a2c262223241e1e1614101010090c060c0cff10ff1516ff1a1a1a1614131516ffff191e1eff222223242024ff20a0281e1e1e1e1a1a1a151616141217931616141315ff16ffff22242324ff28ff262cff303232ff32303121242223241e1e1a1a15141616100c0c090c08ff101010ffff1616141215ff1a18981e1eff24222324ff21a1282823241a1a1a161412151617931413151616ff16ff1e1e1e1eff2422ff28ff2c2c2c2cff303230312e30ff2eaeff3a3a3a3a363636312c2c2c262223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff2826a62cff303232ff323230312e30ffff3a3a3aff39b93f40403fbd4444403f3e3e3d403f3e403a3a3a3834363630312c2c2c2822232421242223241e1e1e1614121516ff1a1a1a1616100c0c090c08ff101010ff1514ff18981eff24ff21a128281e1e141215161617931315161614ff161a1a1aff1e1eff24222324ffff2cff303230312e3032ff2eae323230312c2c282420242223ff282822232421242223241e1e1e1e16161010100c0c090c08ff10ff1514ff1412151616ff1a1a1a1898ff24ff21a124ff2c2cff30b03334363630312e3032ff33ff34b43cbcff3dbdff43c34848484e4c49c746c647c74b4aca46c647c7484d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand078 : SeedCover 281250000000 282291666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 2650
      0x44484848484848483232312e3032ff3636362c2c241a1a1a1616141315ff161410090c080c0cff101010ff1516ffff1e1e1e1eff222223242022222325a120a028282223242124ff28ff2c2cff3032323132b23132312f303232312c222423241e1e1a1a1a151616141217931616141315ff16ff1e1effff2826241e1614101010090c080c0cff10ff1516ff1a1a1a1614131516ffff1e1e1eff222223241e222223ff20a028ff2c2c2aff3032ff2faf363636ff35b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312e303232ff33363636ff3a3a3a3a312f303232312c2c2a2c2823241e1e1e1e171614131516ff141a1a1affff2224ff2826222223241e1e1a1413151616ff101010090c080c0cff10ff15161614ff1a1aff1e1eff222223241eff20a0ffff303232ff2faf3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff282824222324141215161617931315161614ff141a1a1aff1e1e1e1effff282421242223ff28ff27a72c2c2cff30ff363636ff3aff38b8403f403e3a3a3a312c2c2a2c2823241e1e1e1e1616141215ff161a1a1affff2224ff28262222232420ffffff303232ff3230312c30ff363636ff3aff403f40ff3ebe41443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a323232312e30ff363636312c2c2c2c2823241e1e1e1e1616141315ff16141010100c0c090c08ff10ff1516ff1a1a1affff222225a128282422232421ffffff30323232b23232312f30ff363636ff35b53aff403f3e41bd44ff42c24848484838312c2c2c2828241e1e1315161614ff161a1a1a12151616141793ff1e1eff242223ff2822232421242223241e1e1e1a1a1a1616100c080c0c09ff101010ff1514ff1412151616ffff1eff24ff21a1ff2cff303230312a303230ff2eae3230312c2c28282422232421ff21282420242223ffff2c2cff3230b0343636ff3a3a3a3cbc403f3e40ff44443e3a3a3a312c2c2c2c28232420222220a028282422232421ffffff303232ff313232312f303232312c2a2c281e1e1a151616141217931616141315ff161a1aff1e1eff22242324ff282623241a1a1614131516ff14080c0c090cff10101010ff151616ff1aff1e1e1e1eff222223241e2222ff20a0ff2cff30ff2faf363636ff3aff3d403f3eff44ff4848484838312e303230ff3230312c2c2828242223241e1e1e1e1412151616ff1a1a1a161010100c080c0c09ff10ff151416ffffffff24282420242223ffff2c2cff32ff33343636312e303230ff33343636ff34b43a3a3aff403f3e40ff3e44443e3d403f3e3e3d403f3eff3cbc443a312f303232ff3230312c2c2828242223241e1e1e1e1413151616ff1a1a1a17ffffff282421242223ffff2c2cff30ff363636ff3a3a3aff403f3e403a31261e22222324ff2823241e1e1e151616141217931616141315ff141a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312c2c2828242223241e1e1e1e161a1a1a14121516161793ffffff282421242223241e1616141215ff1a1a1a1416161010100c090c080cff10ff15ffff1e1e1eff242223ff21a1ff2c2cff303230312a30ff2eae363636ff3a3a3aff403c3e4040c03fbd44443e3d403f3e403a3a3a3830312821242223241e1e1e1a16161010100c090c080cff10ff1514ff1412151616ff1a1aff1eff24222324ff21a1282823241e1a1a121516161417931516161413ff161aff1e1e1eff2422ffff2c2c2c2cff3032ff323230312c2c2c2c2223242024ff28282124222324ff28ffff30b0343636ff3cbc403f3eff3dbd44ff43c34848443f3e3e363636282222232420ff28282421242223ffff2c2c2c2cff30323231ff3132312c2c2a2c23241e1e1e1a121516161417931516161413ff161a1aff1eff2224ff2826222223241e1a1a1616141315ff1614100c090c080cff101010ff1516ff1aff1e1e1eff222223241eff20a028ffff3032ffff3a3a3a3aff3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312f303232312a2c2223241e1e1e14100c090c080cff101010ff151616ff1a1a1a1413151616ffff1eff222223241e22ff20a0281616141315ff141a1a1a17ff1e1e1e1eff22242324ff2826ff2c2cff303232ff2faf3230312c2c2c2c2823241e1a1a1a141215161617931315161614ff14ff1e1e1eff2422ff282422232421ff28ffff30ffff3aff403f403e3a3a3a363636312a2c2223242022ff28161a1a1a1616141215ffff1e1e1e1eff22242324ff2826ff2c2cff303232ff3230312c30ffff3affff3ebe41443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636323232312e30ff363636312c2c2223242124ff2816161410080c0c090cff101010ff15ff1a1a1a1616141315ffff1e1e1e1eff2222232425a12828ff2c2cff30323232b23232312f30ffff35b53aff41bdff42c248484848443f3e4038343636312c232421242223241e1e1e1e1a141616101010100c080c0c09ffff15ff1614121516ff1a1affff2422ff21a12828242223241e1e1a1a141215161617931315161614ff161aff1e1effff28ff2c2c2cff303230312a303230ff2eae3230312024222324ff28282324212422ff2128ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28202222232420a02828ff2c2cff303232ff313232312f303232312c241e1616141315ff1614101010080c0c090cff10ff1516ff1a1a1aff1e1e1eff222223241e222223ff20a0282423241e1e1516161413ff161a1a1a15161614121793ff1e1eff22ff2826ff2c2c2aff30ff2fafff3aff3dffff48484848443f3e4038343636312e303230ff3230312024222324ff282823241a1a1a161610090c080c0cff101010ff1514ff1412151616ffff1e1e1e1eff2422ff2428ff2c2c2c2cff32ff33343636312e303230ff33ff34b43a3a3aff40ff3e4444403f3e3e3d403f3e3e3dff3cbc443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a171413151616ffff1e1e1e1eff2422ff28ff2c2c2c2cff30ffff3a3a3aff403e3e403a363636312c2c2c262223242024ff281e1e1e1e1a1a1a151616141217931616141315ff16ffff22242324ff28262223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff26a62cff303232ff32303121242223241e1e1a1a15141616100c0c090c08ff101010ffff1616141215ff1aff1e1eff24222324ff21a1282823241a1a1a1614121516179316ff1e1e1e1eff2422ff28ff2c2c2c2cff303230312e30ff2eaeff3a3a3a3a363636323230312e30ffff3a3a3aff39b94040c03fbd4444403f3e3e3d403f3e403a3a3a3834363630312c2c2c2822232421242223241e1e1e1614121516ff1a1a1a1616100c0c090c08ff101010ff1514ffff1eff24ff21a128281e1e141215161617931315161614ff161a1a1aff1e1eff24222324ffff2cff303230312e3032ff2eae323230312c2c282420242223ff282822232421242223241e1e1e1e16161010100c0c090c08ff10ff1514ff1412151616ff1a1a1affff24ff21a124ff2c2cff30b03334363630312e3032ff33ff34b43cbcff3dbdff43c348484848444848484e4c48c849c746c647c74b4aca46c647c748c8494d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand079 : SeedCover 282291666666 283333333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1904
      0x44484848484848483232312e3032ff3636362c2c242024222325a128282223242124ff28ff2c2cff30323231ff3132312f303232312c222423241e1e1a1a1a1516161412179316ff1e1effff28262420242223ff28ff2c2c2aff3032ff2faf363636ff35b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312e303232ff33363636ff3a3a3a3a312f303232312c2c2a2c2823241e1e1e1e17141a1a1affff2224ff2826222223241effffff303232ff2faf3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff282824222324171315161614ff141a1a1aff1e1e1e1effff282421242223ff28ff27a72c2c2cff3033af363636ff3aff38b8403f403e3a3a3a312c2c2a2c2823241e1e1e1e1616141215ff161a1a1affff2224ff28262422232420ffffff303232ff3230312c30ff363636ff3aff403f40ff3ebe41443d403f3e3e3c403f3e3eff3dbd44443e3a3a3a323232312e30ff363636312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636ff35b53aff403f3e41bd44ff42c24848484838312c2c2c2828241e1e1315161614ff161a1a1a17ff1e1eff242223ff282223242124ffff2cff303230312c303230ff2eae3230312c2c28282422232421ff22282420242223ffff2c2cff3230b0343636ff3a3a3a3cbc403f3e40ff44443e3a3a3a312c2c2c2c28232420242225a128282422232421ffffff303232ff313232312f303232312c2a2c281e1e1a15161614121793161a1aff1e1eff22242324ff28262324202422ffff2cff30ff2faf363636ff3aff3d403f3eff44ff4848484838312e303230ff3230312c2c282824282420242223ffff2c2cff32ff343636312e303230ff33343636ff34b43a3a3aff403f3e40ff4044443e3d403f3e3e3d403f3eff3cbc443a312f303232ff3230312c2c2828242223241e1e1e1e1413151616ff1a1a1a17ffffff282421242223ffff2c2cff30ff363636ff3a3a3aff403f3e403a31261e22222324ff2823241e1e1e15161614121793161a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312c2c2828242223241e1e1e1e161a1a1a17ffffff282421242223ffff2c2cff303230312c30ff2eae363636ff3a3a3aff403c3e4040c03fbd44443e3d403f3e403a3a3a383031282124222324ff282823241e1a1a171516161413ff161aff1e1e1eff2422ffff2c2c2c2cff303230312c3032ff2eae323230312c2c2c2c2223242024ff28282124222324ff2228ffff30b0343636ff3cbc403f3eff3dbd44ff43c34848443f3e3e36363628242223242025a128282421242223ffff2c2c2c2cff30323231ff3132312f303232312c2c2a2c23241e1e1e1a12151616141793161a1aff1eff2224ff28262422232420ff28ffff3032ff2fafff3a3a3a3aff3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312f303232312a2c2223241e22ff28141a1a1a17ff1e1e1e1eff22242324ff2826ff2c2cff303232ff2faf3230312c2c2c2c2823241e1a1a1a171315161614ff14ff1e1e1eff2422ff282422232421ff28ffff30ffff3aff403f403e3a3a3a363636312a2c2223242024ff28161a1a1a1616141215ffff1e1e1e1eff22242324ff2826ff2c2cff303232ff3230312c30ffff3affff3ebe41443f3e3e3d403f3e3e3c40ff3dbd4444403f3e3e3a3a3a363636323232312e30ff363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ffff35b53aff41bdff42c248484848443f3e4038343636312c2324212422ff2828242223241e1e1a1a171315161614ff161aff1e1effff28ff2c2c2cff303230312c303230ff2eae3230312024222324ff28282324212422ff2228ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28202422232425a12828ff2c2cff303232ff313232312f303232312c2420242223ff282423241e1e161a1a1a15161614121793ff1e1eff22ff2826ff2c2c2aff30ff2fafff3aff3dffff48484848443f3e4038343636312e303230ff3230312024222324ff28282428ff2c2c2c2cff32ff343636312e303230ff33ff34b43a3a3aff40ff404444403f3e3e3d403f3e3e3dff3cbc443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a171413151616ffff1e1e1e1eff2422ff28ff2c2c2c2cff30ffff3a3a3aff403e3e403a363636312c2c2c262223242024ff281e1e1e1e1a1a1a1516161412179316ffff22242324ff28262223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff26a62cff303232ff303230312124222324ff282823241a1a1a1716ff1e1e1e1eff2422ff28ff2c2c2c2cff303230312e30ff2eaeff3a3a3a3a363636323230312e30ffff3a3a3aff39b94040c03fbd4444403f3e3e3d403f3e403a3a3a3834363630312c2c2c282223242124ff28281e1e171315161614ff161a1a1aff1e1eff24222324ffff2cff303230312e3032ff2eae323230312c2c282420242223ff28282223242124ff24ff2c2cff30b034363630312e3032ff33ff34b43cbcff3dbdff43c348484848444848484e4c48c849c746c647c74b4aca46c647c748c8494d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup03 : SeedCover 262500000000 283333333333 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand060 certifiedBand061) (SeedCover.join certifiedBand062 (SeedCover.join certifiedBand063 certifiedBand064))) (SeedCover.join (SeedCover.join certifiedBand065 certifiedBand066) (SeedCover.join certifiedBand067 (SeedCover.join certifiedBand068 certifiedBand069)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand070 certifiedBand071) (SeedCover.join certifiedBand072 (SeedCover.join certifiedBand073 certifiedBand074))) (SeedCover.join (SeedCover.join certifiedBand075 certifiedBand076) (SeedCover.join certifiedBand077 (SeedCover.join certifiedBand078 certifiedBand079)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand080 : SeedCover 283333333333 284375000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1874
      0x44484848484848482c2c2528282223242124ff28ff2c2cff3032323132b232312e3032ff3636362c2c242024222325a128282223242124ff2228ff2c2cff30323231ff3132312f303232312c222423241e1e1a1a1a1516161412179316ff1e1effff28262420242223ff28ff262c2c2aff3032ff2faf363636ff35b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312f303232ff3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff282824222324171315161614ff141a1a1aff1e1e1e1effff282421242223ff28ff27a72c2c2cff3033af363636ff3a38b8403f403e3a3a3a312c2c2a2c2823241e1e1e1e16161412151793161a1a1affff2224ff28262422232420ffff26ff303232ff3230312e30ff363636ff3aff403f40ff3ebe41443d403f3e40ff44443e3a3a3a312c2c2c2c282528282422232421ffffff30323232b23232312e30ff363636312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636ff35b53aff403f3e41bd44ff42c2484848483d403f3e4038312c2c2c2828241e1e1315161614ff161a1a1a17ff1e1eff242223ff282223242124ff27a72cff303230312c303230ff2eae3230312c2c28282422232421ff2228242024222325a1ff2c2cff3230b0343636ff3a3a3a3cbc403f3e40ff3dbd44443e3a3a3a312c2c2c2c28232420242225a128282422232421ff22ffff303232ff313232312f303232312c2a2c281e1e1a15161614121793161a1aff1e1eff22242324ff28262324202422ffff262cff30ff2faf363636ff3aff3d403f3e3e3d403f3eff3cbc44ff4848484838312e303230ff3230312c2c282824282420242223ffff2c2cff32ff343636312e303230ff3230312c2c282824282420242223ffff2c2cff32ff33343636ff34b43a3a3aff403f3e40ff4044443e3d403f3eff443a312f303232ff3230312c2c2828242223241e1e1e1e1413151616ff141a1a1a17ffffff282421242223ff27a72c2cff30ff363636ff3a3a3aff403f3e403a31262024222324ff2823241e1e1e15161614121793161a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312c30ff363636ff3a3a3aff403e3e4040c03fbd4444403d403f3e403a3a3a383031282124222324ff282823241e1a1a171516161413ff161aff1e1e1eff2422ff27a72c2c2c2cff303230312c3032ff2eae323230312c2c2c2c222324202425a128282124222324ff2228ffff30b0343636ff3cbc403f3eff3dbd44ff43c34848443f3e3e36363628242223242025a128282421242223ff22ff2c2c2c2cff30323231ff3132312f303232312c2c2a2c23241e1e1e1a12151616141793161a1aff1eff2224ff28262422232420ff28ff26ff3032ff2fafff3a3a3a3aff3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312f303232ff3230312c2c2c2c2823241e1a1a1a171315161614ff14ff1e1e1eff2422ff282422232421ff28ffff30ffff3aff403f403e3a3a3a363636312a2c2223242024ff28161a1a1a16161412151793ff1e1e1e1eff22242324ff2826ff262c2cff303232ff3230312e30ffff3affff3ebe41443f3e403d40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff30323232b23232312e30ff363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ffff35b53aff41bdff42c248484848443f3e403d403f3e4038343636312c2324212422ff2828242223241e1e1a1a171315161614ff161aff1e1effff2827a72c2c2cff303230312c303230ff2eae323031202422232425a128282324212422ff2228ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff2228202422232425a12828ff2c2cff303232ff313232312f303232312c2420242223ff282423241e1e161a1a1a15161614121793ff1e1eff22ff2826ff262c2c2aff30ff2fafff3aff3d403f3e3e3dff3cbcff48484848443f3e4038343636312e303230ff3230312024222324ff28282428ff2c2c2c2cff32ff343636312e303230ff3230312024222324ff28282428ff2c2c2c2cff32ff33ff34b43a3a3aff40ff404444403f3e3e3dff443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a171413151616ff14ff1e1e1e1eff2422ff2827a72c2c2c2cff30ffff3a3a3aff403e3e403a363636312c2c2c262223242024ff281e1e1e1e1a1a1a1516161412179316ffff22242324ff28262223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff26a62cff303232ff303230312e30ffff3a3a3aff394040c03fbd4444403f3e403d403f3e403a3a3a3834363630312c2c2c282223242124ff28281e1e171315161614ff161a1a1aff1e1eff24222324ff27a72cff303230312e3032ff2eae323230312c2c28242024222325a128282223242124ff24ff2c2cff30b034363630312e3032ff323230312c2c282420242223ff282824ff2c2cffff33ff34b43cbcff3dbdff43c348484848444848484e4c48c849c746c647c74b4aca46c647c748c8494d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand081 : SeedCover 284375000000 285416666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 2242
      0x46484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c242024222325a128282223242124ff2228ff2c2cff30323231ff3132312f303232312c222423241e1e1a1a1a1516161412179316ff1e1effff28262420242223ff28222423241e1e1a1a1a1516161412ff16ff1e1effff28262420242223ff28ff26a62c2c2cff3032ff2faf363636ff35b53a3a3a3aff3d403f3e3e3d403f3e3eff3cbc42443e3a3a3a312f303232ff3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff282824222324171315161614ff141a1a1aff1e1e1e1effff282421242223ff28ff27a72c2c2cff3033af363636ff3aff403f403e3a3a3a312c2c2c2c2823241e1e1e1e16161412151793161a1a1affff2224ff28262422232420ff2823241e1e1e1e1616141215ff161a1a1affff2224ff28262422232420ffff26a6ff303232ff303230312e30ff363636ff3aff403f40ff3ebe41443d403f3e40ff44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636ff35b53aff403f3e41bd44ff42c2484848483d403f3e4038312c2c2c2828241e1e1315161614ff1a1a1a17ff1e1eff242223ff282223242124ff2828241e1e1315161614ff161a1a1a17ff1e1eff242223ff282223242124ffff27a72cff303230312c303230ff2eae3230312c2c28282422232421ff2428242024222325a1ff2c2cff3230b0343636ff3a3a3a3cbc403f3e40ff3dbd44443e3a3a3a312c2c2c2c28232420242225a128282422232421ff22ffff303232ff313232312f303232312c2c2c281e1e1a15161614121793161a1aff1e1eff22242324ff28262324202422ff281e1e1a1516161412ff161a1aff1e1eff22242324ff28262324202422ffff26a62cff30ff2faf363636ff3aff3d403f3e3e3d403f3eff3cbc44ff484848483a312e303230ff3230312c2c282824282420242223ffff2c2cff32ff343636312e303230ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff4044443e3d403f3eff443a312f303232ff3230312c2c2828242223241e1e1e1e1413151616ff1a1a1a17ffffff282421242223ff2828242223241e1e1e1e1413151616ff161a1a1a17ffffff282421242223ffff27a72c2cff3033af363636ff3a3a3aff403f3e403a31262024222324ff2823241e1e1e15161614121793161a1a1aff1eff2224ff28ff2c2c2a2cff303232ff3230312e30ff363636ff3a3a3aff403e3e4040c03fbd4444403d403f3e403a3a3a383031282124222324ff282823241e1a1a171516161413ff1aff1e1e1eff2422ff282124222324ff282823241e1a1a171516161413ff161aff1e1e1eff2422ffff27a72c2c2c2cff303230312c3032ff2eae323230312c2c2c2c222324202425a128282124222324ff2428ffff30b0343636ff3cbc403f3eff3dbd44ff43c34848443f3e3e36363628242223242025a128282421242223ff22ff2c2c2c2cff30323231ff3132312f303232312c2c2c2c23241e1e1e1a12151616141793161a1aff1eff2224ff28262422232420ff2823241e1e1e1a1215161614ff161a1aff1eff2224ff28262422232420ff28ff26a6ff3032ff2fafff3a3a3a3aff3d403f3e3e3d40ff3cbc4244403f403e3a3a3a363636312f303232ff3230312c2c2c2c2823241e1a1a1a171315161614ff14ff1e1e1eff2422ff282422232421ff28ffff30ffff3aff403f403e3a3a3a363636312c2c2223242024ff28161a1a1a16161412151793ff1e1e1e1eff22242324ff28262223242024ff28161a1a1a1616141215ffff1e1e1e1eff22242324ff2826ff26a62c2cff303232ff303230312e30ffff3affff3ebe41443f3e403d40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ffff35b53aff41bdff42c248484848443f3e403d403f3e4038343636312c2324212422ff2828242223241e1e1a1a171315161614ff1aff1e1effff282324212422ff2828242223241e1e1a1a171315161614ff161aff1e1effff28ff27a72c2c2cff303230312c303230ff2eae323031202422232425a128282324212422ff2428ff2c2c2c2cff3230b0ff3a3a3a3cbc40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff2228202422232425a12828ff2c2cff303232ff313232312f303232312c2420242223ff282423241e1e161a1a1a15161614121793ff1e1eff22ff28262420242223ff282423241e1e161a1a1a1516161412ffff1e1eff22ff2826ff26a62c2c2cff30ff2fafff3aff3d403f3e3e3dff3cbcff48484848443f3e403a343636312e303230ff3230312024222324ff28282428ff2c2c2c2cff32ff343636312e303230ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff404444403f3e3e3dff443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a171413151616ffff1e1e1e1eff2422ff282124222324ff282823241a1a1a171413151616ff16ff1e1e1e1eff2422ff28ff27a72c2c2c2cff3033afff3a3a3aff403e3e403a363636312c2c2c262223242024ff281e1e1e1e1a1a1a1516161412179316ffff22242324ff28262223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff26a62cff303232ff323232312e30ffff3a3a3aff4040c03fbd4444403f3e403d403f3e403a3a3a3a34363630312c2c2c282223242124ff28281e1e171315161614ff1a1a1aff1e1eff24222324ff282223242124ff28281e1e171315161614ff161a1a1aff1e1eff24222324ffff27a72cff303230312e3032ff2eae323230312c2c28242024222325a128282223242124ff24ff2c2cff30b034363630312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b43cbcff3dbdff43c348484848464848484e4c48c849c746c647c74b4aca46c647c748c8494d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand082 : SeedCover 285416666666 286458333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 2222
      0x46484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c242024222325a128282223242124ff2428ff2c2cff30323231ff32312f303232312c222423241e1e1a1a1a1716ff1e1effff28262420242223ff28222423241e1e1a1a1a1516161412ff16ff1e1effff28282420242223ff28ff26a62c2c2cff3032ff2faf363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff3230312c2824222324171315161614ff1a1a1aff1e1e1e1effff282421242223ff28282422232417141a1a1aff1e1e1e1effff282421242223ff28ff27a72c2c2cff3033af363636ff3aff403f403e3a3a3a312f303232312c2c2c2c2823241e1e1e1e17161a1a1affff2224ff28262422232420ff2823241e1e1e1e1616141215ff161a1a1affff2224ff28282422232420ffff26a6ff303232ff2faf303232312e30ff363636ff3aff403f40ff3ebe41443c403f3e40ff44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636ff35b53aff403f3e41bd44ff42c2484848483d403f3e4038312c2c2c2828241e1e1315161614ff1a1a1a17ff1e1eff242223ff282223242124ff2828241e1e161a1a1a17ff1e1eff242223ff282223242124ffff27a72cff303230312e303230ff2eae3230312c2c28282422232421ff2428242024222325a1ff2c2cff32ff343636ff3a3a3aff403f3e40ff3dbd44443e3a3a3a312c2c2c2c28232420242225a128282422232421ff24ffff303232ff3232312f303232312c2c2c281e1e1a17161a1aff1e1eff22242324ff28262324202422ff281e1e1a1516161412ff161a1aff1e1eff22242324ff28282324202422ffff26a62cff30ff2faf363636ff3aff403f3e3e3a403f3eff3cbc44ff484848483a312e303230ff3230312c2c282824282420242223ffff2c2cff32ff343636312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff4044443e3c403f3eff443a312f303232ff3230312c2c2828242223241e1e1e1e1413151616ff1a1a1a17ffffff282421242223ff2828242223241e1e1e1e161a1a1a17ffffff282421242223ffff27a72c2cff303230312c3033af2eae363636ff3a3a3aff403f3e403a31262024222324ff2823241e1e1e17161a1a1aff1eff2224ff28262024222324ff2823241e1e1e1516161412ff161a1a1aff1eff2224ff28ff26a62c2c2c2cff303232ff3230312e30ff363636ff3a3a3aff403e3e4040c03fbd4444403d403f3e403a3a3a383031282124222324ff282823241e1a1a171516161413ff1aff1e1e1eff2422ff282124222324ff282823241e1a1a17161aff1e1e1eff2422ffff27a72c2c2c2cff303230312e3032ff2eae323230312c2c2c2c222324202425a128282124222324ff2428ffffff343636ffff403f3eff3dbd44ff43c34848443f3e3e36363628242223242025a128282421242223ff24ff2c2c2c2cff30323231ff32312f303232312c2c2c2c23241e1e1e1a17161a1aff1eff2224ff28262422232420ff2823241e1e1e1a1215161614ff161a1aff1eff2224ff28282422232420ff28ff26a6ff3032ff2fafff3a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff3230312c2c2c2c2823241e1a1a1a171315161614ffff1e1e1eff2422ff282422232421ff282823241e1a1a1a1714ff1e1e1eff2422ff282422232421ff28ff27a7ff30ffff3aff403f403e3a3a3a363636312f303232312c2c2223242024ff28161a1a1a17ff1e1e1e1eff22242324ff28262223242024ff28161a1a1a1616141215ffff1e1e1e1eff22242324ff2828ff26a62c2cff303232ff2faf303232312e30ffff3affff3ebe41443f3e403c40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ffff35b53aff41bdff42c248484848443f3e403d403f3e4038343636312c2324212422ff2828242223241e1e1a1a171315161614ff1aff1e1effff282324212422ff2828242223241e1e1a1a17161aff1e1effff28ff27a72c2c2cff303230312e303230ff2eae323031202422232425a128282324212422ff2428ff2c2c2c2cff32ffff3a3a3aff40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff2428202422232425a12828ff2c2cff303232ff3232312f303232312c2420242223ff282423241e1e161a1a1a17ff1e1eff22ff28262420242223ff282423241e1e161a1a1a1516161412ffff1e1eff22ff2828ff26a62c2c2cff30ff2fafff3aff403f3e3e3aff3cbcff48484848443f3e403a343636312e303230ff3230312024222324ff28282428ff2c2c2c2cff32ff343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff404444403f3e3e3cff443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a171413151616ffff1e1e1e1eff2422ff282124222324ff282823241a1a1a1716ff1e1e1e1eff2422ff28ff27a72c2c2c2cff303230312c3033af2eaeff3a3a3aff403e3e403a363636312c2c2c262223242024ff281e1e1e1e1a1a1a1716ffff22242324ff28282223242024ff281e1e1e1e1a1a1a1516161412ff16ffff22242324ff28ff26a62cff303232ff323232312e30ffff3a3a3aff4040c03fbd4444403f3e403d403f3e403a3a3a3a34363630312c2c2c282223242124ff28281e1e171315161614ff1a1a1aff1e1eff24222324ff282223242124ff28281e1e17161a1a1aff1e1eff24222324ffff27a72cff303230312e3032ff2eae323230312c2c28242024222325a128282223242124ff24ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c348484848464848484e4c48c849c746c647c74b4aca46c647c748c8494d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand083 : SeedCover 286458333333 287500000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 2062
      0x3e4036363232312e3032ff36ff3a3a3a3aff403eff44443f3e403a3a3a3636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff34ff3aff40ff44ff4848484846484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c242024222325a128282223242124ff2428ff2c2cff30323231ff32312f303232312c222423241e1e1a1a1a1716ff1e1effff28262420242223ff28222423241e1e1a1a1a1716ff1e1effff28282420242223ff28ff26a62c2c2cff3032ff2faf363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff3230312c282422232417141a1a1aff1e1e1e1effff282421242223ff28ff272c2c2cff3033af363636ff3aff403f403e3a3a3a312f303232312c2c2c2c2823241e1e1e1e17161a1a1affff2224ff28262422232420ff2823241e1e1e1e17161a1a1affff2224ff28282422232420ffff26a6ff303232ff2faf323232312e30ff363636ff3aff403f40ff3ebe41443c403f3e40ff44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636ff353aff403f3e41bd44ff42c2484848483d403f3e4038312c2c2c2828241e1e141a1a1a17ff1e1eff242223ff282223242124ff2828241e1e161a1a1a17ff1e1eff242223ff282223242124ffff27a72cff303230312e303230ff2eae3230312c2c28282422232421ff2428242024222325a1ff2c2cff32ff343636ff343a3a3aff403f3e40ff3dbd44443e3a3a3a312c2c2c2c28232420242225a128282422232421ff24ffff303232ff3232312f303232312c2c2c281e1e1a17161a1aff1e1eff22242324ff28262324202422ff281e1e1a17161a1aff1e1eff22242324ff28282324202422ffff26a62cff30ff2faf36363635b53aff403f3e3e3c403f3eff3cbc44ff484848483a312e303232ff3230312c2c282824282420242223ffff2c2cff32ff34363634b43a3a3aff403f3e40ff404444403c403f3eff443a312f303232ff3230312c2c2828242223241e1e1e1e141a1a1a17ffffff282421242223ff2828242223241e1e1e1e161a1a1a17ffffff282421242223ffff27a72c2cff303230312c3033af2eae363636ff3a3a3aff403f3e403a31282024222324ff2823241e1e1e17161a1a1aff1eff2224ff2826a62c2c2c2cff303232ff303232312e30ff363636ff3a3a3aff403e3e4040c03fbd4444403d403f3e403a3a3a383031282124222324ff282823241e1a1a17141aff1e1e1eff2422ff282124222324ff282823241e1a1a17161aff1e1e1eff2422ffff27a72c2c2c2cff303230312e3032ff2eae323230312c2c2c2c222324202425a128282124222324ff2428ffffff343636ffff403f3eff3dbd44ff43c34848443f3e3e36363628242223242025a128282421242223ff24ff2c2c2c2cff30323231ff32312f303232312c2c2c2c23241e1e1e1a17161a1aff1eff2224ff28262422232420ff2823241e1e1e1a17161a1aff1eff2224ff28282422232420ff28ff26a6ff3032ff2fafff3a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff3230312c2c2c2c2823241e1a1a1a1714ff1e1e1eff2422ff282422232421ff28ff27ff3033afff3aff403f403e3a3a3a363636312f303232312c2c2223242024ff28161a1a1a17ff1e1e1e1eff22242324ff28262223242024ff28161a1a1a17ff1e1e1e1eff22242324ff2828ff26a62c2cff303232ff2faf323232312e30ffff3affff3ebe41443f3e403c40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ffff353aff41bdff42c248484848443f3e403d403f3e4038343636312c2324212422ff2828242223241e1e1a1a17141aff1e1effff282324212422ff2828242223241e1e1a1a17161aff1e1effff28ff27a72c2c2cff303230312e303230ff2eae323031202422232425a128282324212422ff2428ff2c2c2c2cff32ffff343a3a3aff40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff2428202422232425a12828ff2c2cff303232ff3232312f303232312c2420242223ff282423241e1e161a1a1a17ff1e1eff22ff28262420242223ff282423241e1e161a1a1a17ff1e1eff22ff2828ff26a62c2c2cff30ff2faf35b53aff403f3e3e3cff3cbcff48484848443f3e403a343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ff34b43a3a3aff40ff404444403f3e403cff443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a1714ff1e1e1e1eff2422ff282124222324ff282823241a1a1a1716ff1e1e1e1eff2422ff28ff27a72c2c2c2cff303230312c3033af2eaeff3a3a3aff403e3e403a363636312c2c2c282223242024ff281e1e1e1e1a1a1a1716ffff22242324ff2826a62cff303232ff323232312e30ffff3a3a3aff4040c03fbd4444403f3e403d403f3e403a3a3a3a34363630312c2c2c282223242124ff28281e1e17141a1a1aff1e1eff24222324ff282223242124ff28281e1e17161a1a1aff1e1eff24222324ffff27a72cff303230312e3032ff2eae323230312c2c28242024222325a128282223242124ff24ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ffff2cff303232ff3232312f30ff3636ff3a3a3aff403f3eff4244403e3a3a3a3a3632312f3032ff333636ffff403fffff4e4ccc48c849c746c647c74b4aca46c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand084 : SeedCover 287500000000 288541666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1930
      0x3e4036363232312e3032ff36ff3a3a3a3aff403eff44443f3e403a3a3a3636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff34ff3aff40ff44ff4848484846484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c242024222325a128282223242124ff2428ff2c2cff30323231ff32312f303232312c222423241e1e1a1a1a1716ff1e1effff28282420242223ff2826a62c2c2cff3032ff2faf363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff3230312c282422232417141a1a1aff1e1e1e1effff282421242223ff28ff2c2c2cff3033af363636ff3aff403f403e3a3a3a312f303232312c2c2c2c2823241e1e1e1e17161a1a1affff2224ff28282422232420ff26a6ff303232ff2faf323232312e30ff363636ff3aff403f40ff3ebe41443c403f3e40ff44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636ff3aff403f3e41bd44ff42c2484848483d403f3e4038312c2c2c2828241e1e161a1a1a17ff1e1eff242223ff282223242124ffff272cff303230312e303232ff2eae3230312c2c28282422232421ff2428242024222325a1ff2c2cff32ff343636312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff3dbd44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c28232420242225a128282422232421ff24ffff303232ff3232312f303232312c2c2c281e1e1a17161a1aff1e1eff22242324ff28282324202422ff26a62cff30ff2faf363636ff35b53aff403f3e3e3c403f3eff3cbc44ff484848483a312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff3a3a3aff403f3e40ff404444403c403f3eff443a312f303232ff3230312c2c2828242223241e1e1e1e161a1a1a17ffffff282421242223ffff272c2cff303230312c3033af2eae363636ff3a3a3aff403f3e403a31282024222324ff2823241e1e1e17161a1a1aff1eff2224ff28ff2c2c2c2cff303232ff303232312e30ff363636ff3a3a3aff403e3e4040c03fbd4444403d403f3e403a3a3a383031282124222324ff282823241e1a1a17161aff1e1e1eff2422ffff272c2c2c2cff303232312e3032ff2eae323230312c2c2c2c222324202425a128282124222324ff2428ffffff34363632312e3032ff323230312c2c2c2c2223242024ff28282428ffffff343636ff34b4ff403f3eff3dbd44ff43c34848443f3e3e363636282528282421242223ffff2c2c2c2cff30323231ff32312f3032ff36363628242223242025a128282421242223ff24ff2c2c2c2cff30323231ff32312f303232312c2c2c2c23241e1e1e1a17161a1aff1eff2224ff28282422232420ff2826a6ff3032ff2fafff35b53a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff3230312c2c2c2c2823241e1a1a1a1714ff1e1e1eff2422ff282422232421ff28ffff3033afff3aff403f403e3a3a3a363636312f303232312c2c2223242024ff28161a1a1a17ff1e1e1e1eff22242324ff282826a62c2cff303232ff2faf323232312e30ffff3affff3ebe41443f3e403c40ff4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ffff3aff41bdff42c248484848443f3e403d403f3e4038343636312c2324212422ff2828242223241e1e1a1a17161aff1e1effff28ff272c2c2cff303230312e303232ff2eae323031202422232425a128282324212422ff2428ff2c2c2c2cff32ff343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff3dbd4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2223242124ff2428202422232425a12828ff2c2cff303232ff3232312f303232312c2420242223ff282423241e1e161a1a1a17ff1e1eff22ff282826a62c2c2cff30ff2fafff35b53aff403f3e3e3cff3cbcff48484848443f3e403a343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff3a3a3aff40ff404444403f3e403cff443f3e403a363636312f303232ff3230312124222324ff282823241a1a1a1716ff1e1e1e1eff2422ff28ff272c2c2c2cff303230312c3033af2eaeff3a3a3aff403e3e403a363636312c2c2c282223242024ff281e1e1e1e1a1a1a1716ffff22242324ff28ff2cff303232ff323232312e30ffff3a3a3aff4040c03fbd4444403f3e403d403f3e403a3a3a3a34363630312c2c2c282223242124ff28281e1e17161a1a1aff1e1eff24222324ffff272cff303232312e3032ff2eae323230312c2c28242024222325a128282223242124ff24ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ffff2cff303232ff3232312f30ff3636ff3a3a3aff403f3eff4244403e3a3a3a3a3632312f3032ff333636ffff403fffff4e4ccc48c849c746c647c74b4aca46c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand085 : SeedCover 288541666666 289583333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1172
      0x3e4036363232312e3032ff36ff3a3a3a3aff403eff44443f3e403a3a3a3636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff3434b43aff40ff44ff4848484846484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c242024222325a128282223242124ff2428ff2c2cff30323231ff32312f3032ff363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff33363636ff3aff403f403e3a3a3a312f303232ff323232312e30ff363636ff3aff403f40ff3ebe41443c403f3e40ff44444144ff42c2484848483d403f3e403a312e303232ff3230312c2c28282422232421ff2428242024222325a1ff2c2cff32ff343636312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff3dbd3e44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c28232420242225a128282422232421ff24ffff303232ff3232312f30ff363636ff35b53aff403f3e3e3c403f3e41bd3cbc44ff48484848404444403c403f3eff443a312f303232ff3230312e3033af363636ff3a3a3aff403f3e403a323232312e30ff363636ff3a3a3aff403e3e4040c03fbd4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c222324202425a128282124222324ff2428ffffff34363632312e3032ff323230312c2c2c2c2223242024ff28282428ffffff343636ff34b4ff403f3eff3dbd44ff43c34848443f3e3e363636282528282421242223ffff2c2c2c2cff30323231ff32312f3032ff36363628242223242025a128282421242223ff24ff2c2c2c2cff30323231ff32312f3032ffff35b53a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff33ff3aff403f403e3a3a3a363636312f303232ff323232312e30ffff3affff3ebe41443f3e403c40ff444441ff42c248484848443f3e403d403f3e403a343636312e303232ff323031202422232425a128282324212422ff2428ff2c2c2c2cff32ff343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff3dbd3e4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2223242124ff2428202422232425a12828ff2c2cff303232ff3232312f30ffff35b53aff403f3e3e3c41bd3cbcff4848484844404444403f3e403cff443f3e403a363636312f303232ff3230312e3033afff3a3a3aff403e3e403a363636323232312e30ffff3a3a3aff4040c03fbd4444403f3e403d403f3e403a3a3a3a34363632312e3032ff323230312c2c28242024222325a128282223242124ff24ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ffff2cff303232ff3232312f30ff3636ff353a3a3aff403f3eff4244403e3a3a3a3a3632312f3032ff333636ffff403fffff4e4ccc48c849c746c647c7484bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand086 : SeedCover 289583333333 290625000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1122
      0x3e4036363232312e3032ff36ff3a3a3a3aff403e3fbd44443f3e403a3a3a3636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff3434b43aff40ff44ff4848484846484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c2528282223242124ff2428ff2c2cff30323231ff32312f3032ff363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff33363636ff3aff403f403e3a3a3a312f303232ff323232312e30ff363636ff3aff403f40ff3ebe443c403f3e40ff44444144ff42c2484848483d403f3e403a312e303232ff3230312c2c28282428242024222325a1ff2c2cff32ff343636312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff3dbd3e44443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c282528282422232421ff24ffff303232ff3232312f30ff363636ff35b53aff403f3e3e3c403f3e41bd3cbc44ff48484848404444403c403f3eff443a312f303232ff3232312e3033af363636ff3a3a3aff403f3e403a323232312e30ff363636ff3a3a3aff403e3e40ff3fbd4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c222324202425a128282428ffffff34363632312e3032ff323230312c2c2c2c2223242024ff28282428ffffff343636ff34b4ff403f3eff3dbd44ff43c34848443f3e3e363636282528282421242223ffff2c2c2c2cff30323231ff32312f3032ff363636282528282421242223ff24ff2c2c2c2cff30323231ff32312f3032ffff35b53a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff33ff3aff403f403e3a3a3a363636312f303232ff323232312e30ffff3affff3ebe443f3e403c40ff444441ff42c248484848443f3e403d403f3e403a343636312e303232ff323031202422232425a128282428ff2c2c2c2cff32ff343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff3dbd3e4444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2223242124ff2428252828ff2c2cff303232ff3232312f30ffff35b53aff403f3e3e3c41bd3cbcff4848484844404444403f3e403cff443f3e403a363636312f303232ff3232312e3033afff3a3a3aff403e3e403a363636323232312e30ffff3a3a3aff40ff3fbd4444403f3e403d403f3e403a3a3a3a34363632312e3032ff323230312c2c28242024222325a1282824ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ffff2cff303232ff3232312f30ff3636ff353a3a3aff403f3eff4244403e3a3a3a3a3632312f3032ff333636ffff403fff3eff4e4ccc48c849c746c647c7484bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand087 : SeedCover 290625000000 291666666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1188
      0x3e4036363032312e3032ff36ff3a3a3a3aff403fff3f44443f3e403a3a3a3636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff343636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff34ff34b43aff40ff44ff4848484846484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c2528282223242124ff2428ff2c2cff30323231ff32312f3032ff363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff323232312e3033af363636ff3aff403f403ebe443c403f3e40ff44443e3a3a3a323232312e30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e403a312e303232ff3230312c2c28282428242024222325a1ff2c2cff32ff343636312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff3dbd4044443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c282528282422232421ff24ffff303232ff3232312f30ff363636ff35b53aff403f3e403c403f3e41bd3cbc44ff484848483a312f303232ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff303232312e3033af363636ff3a3a3aff403f3e40ff3f4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c222324202425a128282428ffffff34363632312e3032ff323230312c2c2c2c2223242024ff28282428ffffff343636ff34b4ff403f3eff3dbd44ff43c34848443f3e3e363636282528282421242223ffff2c2c2c2cff30323231ff32312f3032ff363636282528282421242223ff24ff2c2c2c2cff30323231ff32312f3032ffff35b53a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff323232312e3033afff3aff3ebe443f3e403c40ff4444403f403e3a3a3a363636323232312e30ffff3affff41ff42c248484848443f3e403d403f3e403a343636312e303232ff323031202422232425a128282428ff2c2c2c2cff32ff343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff3dbd404444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2223242124ff2428252828ff2c2cff303232ff3232312f30ffff35b53aff403f3e403c41bd3cbcff48484848443f3e403a363636312f303232ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff303232312e3033afff3a3a3aff40ff3f4444403f3e403d403f3e403a3a3a3a34363632312e3032ff323230312c2c28242024222325a1282824ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ffff2cff303232ff3232312f30ff363636312c2c2c282528282422232421ffff2cff303232ff3232312f30ff3636ff35b53a3a3aff403f3eff4244403e3a3a3a3a3632312f3032ff333636ffff403f3ebeff4e4ccc48c849c746c647c7484bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand088 : SeedCover 291666666666 292708333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1142
      0x3e4036362f30323231ff3232312e3032ff36ff3a3a3a3aff403fff3f44443f3e403a3a3a3636312e303232ff3230312c2528282428ff2c2c2cff32ff343636312e303232ff3230312c2024222324ff28282428ff2c2c2cff32ff34ff34b43aff40ff44ff4848484846484848484848482c2c2528282223242124ff28ff2c2cff30323231ff32312f3032ff3636362c2c2528282428ff2c2cff30323231ff32312f3032ff363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff323232312e3033af363636ff3aff403f403ebe443c403f3e40ff44443e3a3a3a323232312e30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e403a312e303232ff3230312c2c2828242825ff2c2cff32ff343636312e303232ff3230312c2c282824282420242223ffff2c2cff32ff343636ff34b43a3a3aff403f3e40ff3dbd4044443e3a3a3a312c2c2c2c282528282422232421ffffff303232ff3232312f30ff363636312c2c2c2c2825282824ffff303232ff3232312f30ff363636ff35b53aff403f3e403c403f3e41bd3cbc44ff484848483a312f303232ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff323232312e3033af363636ff3a3a3aff403f3e40ff3f4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c2528282428ffffff34363632312e3032ff323230312c2c2c2c2223242024ff28282428ffffff343636ff34b4ff403f3eff3dbd44ff43c34848443f3e3e363636282528282421242223ffff2c2c2c2cff30323231ff32312f3032ff3636362825282824ff2c2c2c2cff30323231ff32312f3032ffff35b53a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff323232312e3033afff3aff3ebe443f3e403c40ff4444403f403e3a3a3a363636323232312e30ffff3affff41ff42c248484848443f3e403d403f3e403a343636312e303232ff3230312528282428ff2c2c2c2cff32ff343636312e303232ff3230312024222324ff28282428ff2c2c2c2cff32ffff34b43a3a3aff40ff3dbd404444403f3e3e3a3a3a363636312c2c2223242124ff28252828ff2c2cff303232ff3232312f30ff363636312c2c2428252828ff2c2cff303232ff3232312f30ffff35b53aff403f3e403c41bd3cbcff48484848443f3e403a363636312f303232ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff323232312e3033afff3a3a3aff40ff3f4444403f3e403d403f3e403a3a3a3a34363632312e3032ff323230312c2c2825282824ff2c2cffff34363632312e3032ff323230312c2c282420242223ff282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ffff2cff303232ff3232312f30ff363636312c2c2c2825282822ff2cff303232ff3232312f30ff3636ff35b53a3a3aff403f3eff4244403e3a3a3a3a3632312f3032ff303232312e33af3636ffff403f3ebeff4e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand089 : SeedCover 292708333333 293750000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=9)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1160
      0x3e4036362f30323231ff3232312e3032ff36ff3a3a3a3aff403fff44443f3e403d403f3e403a3a3a3636312e303232ff3230312c2528282428ff2c2c2cff32ff343636312e303232ff3230312c202422232425a128282428ff2c2c2cff32ff36ff34b43aff40ff3dbd44ff4848484846484848484848482c2c2528282223242124ff2228ff2c2cff30323231ff32312f3032ff3636362c2c2528282428ff2c2cff30323231ff32312f3032ff363636ff35b53a3a3a3aff403f3e3e3c403f3e3eff3cbc42443e3a3a3a312f303232ff323232312e3033af363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a323232312e30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e403a312e303232ff3230312c2c2828242825ff2c2cff32ff343636312e303232ff3230312c2c28282428242024222325a1ff2c2cff32ff363636ff34b43a3a3aff403f3e40ff3dbd4044443e3a3a3a312c2c2c2c282528282422232421ff22ffff303232ff3232312f30ff363636312c2c2c2c2825282824ffff303232ff3232312f30ff363636ff35b53aff403f3e403c403f3e41bd3cbc44ff484848483a312f303232ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff323232312e3033af363636ff3a3a3aff403f3e40ff4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c2528282428ffffff34363632312e3032ff323230312c2c2c2c222324202425a128282428ffffff363636ff34b4ff403f3eff3dbd44ff43c34848443f3e3e363636282528282421242223ff22ff2c2c2c2cff30323231ff32312f3032ff3636362825282824ff2c2c2c2cff30323231ff32312f3032ffff35b53a3a3a3aff403f3e3e3c40ff3cbc4244403f403e3a3a3a363636312f303232ff323232312e3033afff3affff443f3e403c40ff4444403f403e3a3a3a363636323232312e30ffff3affff41ff42c248484848443f3e403d403f3e403a343636312e303232ff3230312528282428ff2c2c2c2cff32ff363636312e303232ff323031202422232425a128282428ff2c2c2c2cff32ffff34b43a3a3aff40ff3dbd404444403f3e3e3a3a3a363636312c2c2223242124ff2228252828ff2c2cff303232ff3232312f30ff363636312c2c2428252828ff2c2cff303232ff3232312f30ffff35b53aff403f3e403c41bd3cbcff48484848443f3e403a363636312f303232ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff323232312e3033afff3a3a3aff40ff4444403f3e403d403f3e403a3a3a3a34363632312e3032ff323230312c2c2825282824ff2c2cffff36363632312e3032ff323230312c2c28242024222325a1282824ff2c2cffffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c282528282422232421ff22ff2cff303232ff3232312f30ff363636312c2c2c2825282824ff2cff303232ff3232312f30ff3636ff35b53a3a3aff403f3e3e38403f3eff3cbc4244403e3a3a3a3a3632312f3032ff303232312e33af3636ffff403fffff4e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand090 : SeedCover 293750000000 294791666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1090
      0x3e4036362f30323231ff3232312e303233af36ff3a3a3a3aff403fff44443f3e403d403f3e403a3a3a3636312e303232ff3230312c2528282428ff2c2c2cff32ff3634b43aff40ff3dbd44ff4848484846484848484848482c2c2528282228ff2c2cff30323231ff32312f3032ff363636ff353a3a3a3aff403f3e3e3c403f3e40ff3cbc42443e3a3a3a312f303232ff323232312e3033af363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312c2c2c2c2823241e1e1e1e16161410100e1010ff15ff1614131516ff1a1a1affff2224ff2828242223241e1e1c1e1effffffff30323232b23232312c2a2c2c2c2eae30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e403a312e303232ff3230312c2c2828242825ff2c2cff32ff36363634b43a3a3aff403f3e40ff3dbd4044443e3a3a3a312c2c2c2c2825282822ffff303232ff3232312f30ff363636ff353aff403f3e403c403f3e41bd3cbc44ff484848483a312c2c2c2a2cff2f303232ff3230312c2c2828242223241e1e1e1e141010101010ff151616ff1a1a1a1612151616ffffffff28241e1e1c1e1eff242223ffff2c2cff32ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff323232312e3033af363636ff3a3a3aff403f3e40ff4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c2528282428ffffff36363634b4ff403f3eff3dbd44ff43c34848443f3e3e3636362825282822ff2c2c2c2cff30323231ff32312f3032ffff353a3a3a3aff403f3e403c40ff3cbc4244403f403e3a3a3a363636312f303232ff323232312e3033afff3affff443f3e403c40ff4444403f403e3a3a3a363636312c2c2223241e1e1e1c1eff24ff281616141315ff1a1a1a1616140e10101010ff15ffff1e1e1e1eff22242324ff2828ff2c2cff30323232b23232312c2c2c2c2a2eae30ffff3affff41ff42c248484848443f3e403d403f3e403a363636312e303232ff3230312528282428ff2c2c2c2cff32ff34b43a3a3aff40ff3dbd404444403f3e3e3a3a3a363636312c2c2228252828ff2c2cff303232ff3232312f30ffff353aff403f3e403c41bd3cbcff48484848443f3e403a363636312c2a2c2c2cff2f303232ff3230311e1e1e1c1eff24222324ff282823241a1a1a1616121516ff141010101010ff151616ffff1e1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff323232312e3033afff3a3a3aff40ff4444403f3e403d403f3e403a3a3a3a36363632312e3032ff323230312c2c2825282824ff2c2cffff34b4ffff3dbdff43c3484848484648484848464848443e3a36312c2c2c2825282822ff2cff303232ff3232312f30ff3636ff353a3a3aff403f3e3e3a403f3eff3cbc4244403e3a3a3a3a3632312f3032ff30303232312e33af3636ffff403fffff4e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand091 : SeedCover 294791666666 295833333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1080
      0x3e4036362f30323231ff3232312e303233af36ff3a3a3a3aff403fff44443f3e403d403f3e403a3a3a3636312e303232ff3230312c2528282428ff2c2c2cff32ff36ff3aff40ff3dbd44ff4848484846484848484848482c2c2528282428ff2c2cff30323231ff32312f3032ff363636ff3a3a3a3aff403f3e3e3c403f3e40ff3cbc42443e3a3a3a312f303232ff323232312e3033af363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141010101010ff15ff1614131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b23232312c2a2c2c2c2eae30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e403a312e303232ff3230312c2c2828242825ff2c2cff32ff363636ff3a3a3aff403f3e40ff3dbd4044443e3a3a3a312c2c2c2c2825282824ffff303232ff3232312f30ff363636ff3aff403f3e403c403f3e41bd3cbc44ff484848483a312c2c2c2a2cff2f303232ff3230312c2c2828242223241e1e1e1e141010101010ff151616ff1a1a1a1612151616ffffffff28241e1e1c1e1eff242223ffff2c2cff32ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff323232312e3033af363636ff3a3a3aff403f3e40ff4444403d403f3e403a3a3a3a32312e3032ff323230312c2c2c2c2528282428ffffff363636ffff403f3eff3dbd44ff43c34848443f3e3e3636362825282824ff2c2c2c2cff30323231ff32312f3032ffff3a3a3a3aff403f3e403c40ff3cbc4244403f403e3a3a3a363636312f303232ff323232312e3033afff3affff443f3e403c40ff4444403f403e3a3a3a363636312c2c2223241e1e1e1c1eff24ff281616141315ff1a1a1a1616141010101010ff15ffff1e1e1e1eff24242324ff2828ff2c2cff30323232b23232312c2c2c2c2a2eae30ffff3affff41ff42c248484848443f3e403d403f3e403a363636312e303232ff3230312528282428ff2c2c2c2cff32ffff3a3a3aff40ff3dbd404444403f3e3e3a3a3a363636312c2c2428252828ff2c2cff303232ff3232312f30ffff3aff403f3e403c41bd3cbcff48484848443f3e403a363636312c2a2c2c2cff2f303232ff3230311e1e1e1c1eff24222324ff282823241a1a1a1616121516ff141010101010ff151616ffff1e1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff323232312e3033afff3a3a3aff40ff4444403f3e403d403f3e403a3a3a3a36363632312e3032ff323230312c2c2825282824ff2c2cffffffffff3dbdff43c3484848484648484848464848443e3a36312c2c2c2825282824ff2cff303232ff3232312f30ff3636ff3a3a3aff403f3e3e3a403f3eff3cbc4244403e3a3a3a3a3632312f3032ff32303232312e33af3636ffff403fffff4e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand092 : SeedCover 295833333333 296875000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 702
      0x3e4036362f30323231ff323336ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484846484848484848483c403f3e40ff42443e3a3a3a323232312e3033af363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141010101010ff151793161010100e101494131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b23232312c2a2c2c2c2eae30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e40ff404444403c403f3e41bd44ff484848483a312c2c2c2a2cff2f303232ff3230312c2c2828242223241e1e1e1e141010101010ff151616ff141a1a1a16121010101010ff151616ffffffff28241e1e1e1e1eff242223ffff2c2cff32ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff3233363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff43c34848443f3e403c40ff4244403f403e3a3a3a363636323232312e3033afff3affff443f3e403c40ff4444403f403e3a3a3a363636312c2c2223241e1e1e1c1eff24ff281616100e10101014941315ff1a1a1a1616141010101010ff151793ff1e1e1e1eff24242324ff2828ff2c2cff30323232b23232312c2c2c2c2a2eae30ffff3affff41ff42c248484848443f3e403d40ff404444403f3e403c41bdff48484848443f3e403a363636312c2a2c2c2cff2f303232ff3230311e1e1e1e1eff24222324ff282823241a1a1a1616121010101010ff1516ff141010101010ff151616ff14ff1e1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff3233ff3a3a3aff40ff4444403f3e403dffff43c348484848464848484846484844403c403f3eff4244403e3a3a3a3a3632303232312e33af3636ffff403fffff4e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand093 : SeedCover 296875000000 297916666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 704
      0x3e4036362f30323231ff323336ff3a3a3a3aff403fff44443f3e403d40ff4443c34848484846484848484848483c403f3e40ff42443e3a3a3a323232312e3033af363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312c2c2c2c2823241e1e1e1e1616141010101010ff151793161010100e101494131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b23232312c2a2c2c2c2eae30ff363636ff3aff403f40ff4144ff42c2484848483d403f3e40ff404444403c403f3e41bd44ff484848483a312c2c2c2a2cff2f303232ff3232312c2c2828242223241e1e1e1e141010101010ff151616ff141a1a1a16121010101010ff151616ffffffff28241e1e1e1e1eff242223ffff2c2cff32ff33363636ff3a3a3aff403f3e4040c04444403d403f3eff443a312f303232ff3233363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff43c34848443f3e403c40ff4244403f403e3a3a3a363636323232312e3033afff3affff443f3e403c40ff4444403f403e3a3a3a363636312c2c2223241e1e1e1c1eff24ff281616100e10101014941315ff1a1a1a1616141010101010ff151793ff1e1e1e1eff24242324ff2828ff2c2cff30323232b23232312c2c2c2c2a2eae30ffff3affff41ff42c248484848443f3e403d40ff404444403f3e403c41bdff48484848443f3e403a363636312c2a2c2c2cff2f303232ff3232311e1e1e1e1eff24222324ff282823241a1a1a1616121010101010ff1516ff141010101010ff151616ff14ff1e1e1e1eff2422ff28ff2c2c2c2cff32ff33ff3a3a3aff4040c04444403f3e403dff443f3e403a363636312f303232ff3233ff3a3a3aff40ff4444403f3e403dffff43c348484848464848484848484844403c403f3eff4244403e3a3a3a3a3632303232312e33af3636ffff403fffff424e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand094 : SeedCover 297916666666 298958333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1018
      0x3e4036362f30323231ff3336ff3a3a3a3aff403fff44443f3e403d40ff443e4036362f30323231ff323336ff3a3a3a3aff403fff44443f3e403d40ff44ff43c34848484846484848484848483c403f3e40ff42443e3a3a3a323232312e3033af363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312f303232312c2c2c2c2823241e1e1e1e1616141010101010ff151793161010100e101494131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b22faf3232312c2a2c2c2c2eae30ff363636ff3aff403f40ff44ff42c2484848483d403f3e403a312c2c2c2a2cff303232ff3230312c2c28282422232421ff2128241e1e1c1e1eff242223ffff2c2cff32ff363636ff3a3a3aff403f3e40ff40c044443e3a3a3a312c2c2c2c2823241e242420a02828242223241e1e1c1e1effffffff303232ff3232312c2a2c2c2cff30ff363636ff3aff403f40403c403f3eff41bd44ff484848483a312c2c2c2a2cff2f303232ff3232312c2c2828242223241e1e1e1e141010101010ff151616ff161a1a1a16121010101010ff151616ffffffff28241e1e1e1e1eff242223ffff2c2cff323232312c32ff2eae33363636ff3a3a3aff403f3e40ff4444403d403f3eff443a312f303232ff3233363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff43c34848443f3e403c40ff4244403f403e3a3a3a363636323232312e3033afff3affff443f3e403c40ff4444403f403e3a3a3a363636312f303232312c2c2223241e1e1e1c1eff24ff281616100e10101014941315ff1a1a1a1616141010101010ff151793ff1e1e1e1eff24242324ff2828ff2c2cff30323232b22faf3232312c2c2c2c2a2eae30ffff3affffff42c248484848443f3e403d403f3e403a363636312c2a2c2c2cff303232ff3230311e1e1e1c1eff24222324ff28282324212422ff2128ff2c2c2c2cff32ffff3a3a3aff40ff40c04444403f403e3a3a3a363636312c2c2223241e1e1e1c1eff24ff281e2424232420a02828ff2c2cff303232ff3232312c2c2c2c2aff30ffff3aff403f3e403cff41bdff48484848443f3e403a363636312c2a2c2c2cff2f303232ff3232311e1e1e1e1eff24222324ff282823241a1a1a1616121010101010ff1516ff141010101010ff151616ff16ff1e1e1e1eff2422ff28ff2c2c2c2cff323232312c32ff2eae33ff3a3a3aff40ff4444403f3e403dff443f3e403a363636312f303232ff3233ff3a3a3aff40ff4444403f3e403dffff43c348484848464848484848484844403c403f3eff4244403e3a3a3a3a3632303232312e33af3636ffff403fff44403c403f3eff4444403e3a3a3a3a3632303232312eff3636ffff403fffff42c24e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand095 : SeedCover 298958333333 300000000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1006
      0x3e4036362f30323231ff3336ff3a3a3a3aff403fff44443f3e403d40ff443e403636323336ff3a3a3a3aff403fff44443f3e403d40ff44ff43c34848484846484848484848483c403f3e40ff42443e3a3a3a3233363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312f303232312c2c2c2c281e1e1e1e1eff23241e1e1e1e1616141010101010ff151793161010100e10ff131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b22faf3232312c2a2c2c2c2eae30ff363636ff3aff403f40ff44ff42c2484848483c3d403f3e403a312c2c2c2a2cff303232ff3230312c2c28282422232421ff2128241e1e1c1e1eff242223ffff2c2cff32ff363636ff3a3a3aff403f3e40ff40c044443e3a3a3a312c2c2c2c2823241e242420a02828242223241e1e1c1e1effffffff303232ff3232312c2a2c2c2cff30ff363636ff3aff403f40403c3d403f3eff41bd44ff484848483a312c2c2c2a2cff2f303232ff3232312c2c2828241e1e1e1e1c22a223241e1e1e1e141010101010ff151616ff161a1a1a16121010101010ff1616ffffffff28241e1e1e1e1eff242223ffff2c2cff323232312c32ff2eae33363636ff3a3a3aff403f3e40ff4444403d403f3eff443a3233363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff43c34848443f3e403c40ff4244403f403e3a3a3a3636363233ff3affff443f3e403c40ff4444403f403e3a3a3a363636312f303232312c2c2223241e1e1e1c1eff24ff281616100e101010ff1315ff1a1a1a1616141010101010ff151793ff1e1e1e1eff24241e1e1e1e1eff2324ff2828ff2c2cff30323232b22faf3232312c2c2c2c2a2eae30ffff3affffff42c248484848443f3e403c3d403f3e403a363636312c2a2c2c2cff303232ff3230311e1e1e1c1eff24222324ff28282324212422ff2128ff2c2c2c2cff32ffff3a3a3aff40ff40c04444403f403e3a3a3a363636312c2c2223241e1e1e1c1eff24ff281e2424232420a02828ff2c2cff303232ff3232312c2c2c2c2aff30ffff3aff403f3e403c3dff41bdff48484848443f3e403a363636312c2a2c2c2cff2f303232ff3232311e1e1e1e1eff24222324ff282823241a1a1a1616121010101010ff16ff141010101010ff151616ff16ff1e1e1e1eff241e1e1e1e1c22a2ff28ff2c2c2c2cff323232312c32ff2eae33ff3a3a3aff40ff4444403f3e403dff443f3e403a3636363233ff3a3a3aff40ff4444403f3e403dffff43c348484848464848484848484844403c403f3eff4244403e3a3a3a3a3632333636ffff403fff44403c403f3eff4444403e3a3a3a3a3632303232312eff3636ffff403fffff42c24e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand096 : SeedCover 300000000000 301041666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1164
      0x3e4036362a2c2c2c2cff2f30323231ff3032312c3232ff3336ff3a3a3a3aff403fff44443f3e403d40ff443e403636323336ff3a3a3a3aff403fff44443f3e403d40ff44ff43c34848484846484848484848483c403f3e40ff42443e3a3a3a3233363636ff3aff403f40ff443c403f3e40ff44443e3a3a3a312f303232312c2c2c2c281e1e1e1e1eff23241e1e1e1e17161010100e10ff131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b22faf3232312c2a2c2c2c2eae3033af363636ff3aff403f40ff44ff42c248484848383a3a3a3a3cbc3d403f3e403a312c2c2c2a2cff303232ff3232312c2c28282422232421242223241e1e1e1e141010101010ff151616ff141a1a1a16121010101010ff1616ffffffff21a128241e1e1e1e1eff242223ffff2c2cff32ff363636ff3a3a3aff403f3e40ff40c044443e3a3a3a312c2c2c2c2823241e1e1e1e1616141010101010ff151795161010100e10ff131516ff1a1a1affff242423241e2424ff20a02828242223241e1e1e1e1effffffff303232ff3232312c2a2c2c2cff30ff363636ff3aff403f40403a3a3a383a3cbc3d403f3eff41bd44ff484848483a312c2c2c2a2cff2f303232ff303232312c2c2828241e1e1e1e1c22a223241e1e1e1e161a1a1a16121010101010ff1616ffffffff28241e1e1e1e1eff242223ffff2c2cff323232312c32ff2eae33363636ff3a3a3aff403f3e40ff4444403d403f3eff443a3233363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff43c34848443f3e403c40ff4244403f403e3a3a3a3636363233ff3affff443f3e403c40ff4444403f403e3a3a3a363636312f303232312c2c2223241e1e1e1c1eff24ff281616100e101010ff1315ff1a1a1a17ff1e1e1e1eff24241e1e1e1e1eff2324ff2828ff2c2cff30323232b22faf3232312c2c2c2c2a2eae3033afff3affffff42c248484848443f3e40383a3a3a3a3cbc3d403f3e403a363636312c2a2c2c2cff303232ff3232311e1e1e1e1eff24222324ff2828232421242223241a1a1a1616121010101010ff16ff141010101010ff151616ff14ff1e1e1e1eff2422ff21a128ff2c2c2c2cff32ffff3a3a3aff40ff40c04444403f403e3a3a3a363636312c2c2223241e1e1e1e1eff24ff281616100e101010ff1315ff1a1a1a1616141010101010ff151795ff1e1e1e1eff242423241e24242324ff20a02828ff2c2cff303232ff3232312c2c2c2c2aff30ffff3aff403f3e403a3a3a383a3cbc3dff41bdff48484848443f3e403a363636312c2a2c2c2cff2f303232ff303232311e1e1e1e1eff24222324ff282823241a1a1a1616121010101010ff16ff16ff1e1e1e1eff241e1e1e1e1c22a2ff28ff2c2c2c2cff323232312c32ff2eae33ff3a3a3aff40ff4444403f3e403dff443f3e403a3636363233ff3a3a3aff40ff4444403f3e403dffff43c348484848464848484848484844403c403f3eff4244403e3a3a3a3a3632333636ffff403fff44403c403f3eff4444403e3a3a3a3a3632312f303232b2303232312c2c2a2c2c2eae33af3636ffff403fffff42c24e4ccc48c849c746c647c74a4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand097 : SeedCover 301041666666 302083333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1010
      0x3e4036362c2c2c2c2cff2f30323231ff3032312e3232ff3336ff3a3a3a3aff403fff44443f3e403d40ff44ff434848484846484848484848483c403f3e40ff44443e3a3a3a312f303232312c2c2c2c281e1e1e1e1eff241e1e1e1e17161010100e10ff131516ff1a1a1affff2424ff2828242223241e1e1c1e1effffffff30323232b22faf3232312c2a2c2c2c2eae3033af363636ff3aff403f40ff4442c248484848383a3a3a3a3cbc3d403f3e403a312c2c2c2a2cff303232ff3232312c2c2828241e1e1e1e1c22a2232421241e1e1e1e1cff23241e1e1e1e141a1a1a16121010101010ff1616ffffffff21a128241e1e1e1e1eff242223ffff2c2cff32ff363636ff3a3a3aff403f3e40ff40c044443e3a3a3a312c2c2c2c281e1e1e1e1eff241e1e1e1e17161010100e10ff131516ff1a1a1affff24241e1e1e1e1eff2324202424ff20a02828242223241e1e1e1e1effffffff303232ff3232312c2a2c2c2cff30ff363636ff3aff403f40403a3a3a383a3cbc3d403f3eff41bd44ff484848483a312c2c2c2c2cff2f303232ff303232312c2c2828241e1e1e1e1cff23241e1e1e1e161a1a1a16121010101010ff1616ffffffff28241e1e1e1e1eff242223ffff2c2cff323232312e32ff2eae33363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff4348484848464848443f3e403c40ff4444403f403e3a3a3a363636312f303232312c2c2223241e1e1e1c1eff24ff281616100e101010ff1315ff1a1a1a17ff1e1e1e1eff24241e1e1e1e1eff24ff2828ff2c2cff30323232b22faf3232312c2c2c2c2a2eae3033afff3affff42c248484848443f3e40383a3a3a3a3cbc3d403f3e403a363636312c2a2c2c2cff303232ff3232311e1e1e1e1eff24222324ff2828232421241e1e1e1e1c22a223241a1a1a1616121010101010ff16ff14ff1e1e1e1eff241e1e1e1e1cffff21a128ff2c2c2c2cff32ffff3a3a3aff40ff40c04444403f403e3a3a3a363636312c2c2223241e1e1e1e1eff24ff281616100e101010ff1315ff1a1a1a17ff1e1e1e1eff24241e1e1e1e1eff242024241e1e1e1e1eff2324ff20a02828ff2c2cff303232ff3232312c2c2c2c2aff30ffff3aff403f3e403a3a3a383a3cbc3dff41bdff48484848443f3e403a363636312c2c2c2c2cff2f303232ff303232311e1e1e1e1eff24222324ff282823241a1a1a1616121010101010ff16ff16ff1e1e1e1eff241e1e1e1e1cffff28ff2c2c2c2cff323232312e32ff2eae33ff3a3a3aff40ff4444403f3e403dffff4348484848464848484848484844403c403f3eff4444403e3a3a3a3a3632312f303232b2303232312c2c2a2c2c2eae33af3636ffff403fff42c24e4ccc48c849c746c647c74aca4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand098 : SeedCover 302083333333 303125000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 656
      0x3e4036362c2c2c2c2cff2f30323231ff3232312e3232ff3336ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484846484848484848483c403f3e40ff44443e3a3a3a312f30323232b23232312c2a2c2c2c2eae3033af363636ff3aff403f40ff44ff48484848383a3a3a3a3cbc3d403f3e403a312c2c2c2a2cff303232ff3232312c2c2828241e1e1e1e1c22a2232421ff2128241e1e1e1e1eff242223ffff2c2cff32ff2e363636ff3a3a3aff403f3e40ff40c044443e3a3a3a312c2c2c2c281e1e1e1e1eff232420242420a02828242223241e1e1e1e1effffffff3032322faf3232312c2c2c2c2cff30ff363636ff3aff403f40403a3a3a383a3cbc3d403f3eff41bd44ff484848483a312c2c2c2c2cff2f303232ff323232312e32ff33363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f30323232b23232312c2c2c2c2a2eae3033afff3affffff48484848443f3e40383a3a3a3a3cbc3d403f3e403a363636312c2a2c2c2cff303232ff3232311e1e1e1e1eff24222324ff2828232421241e1e1e1e1c22a2ff2128ff2c2c2c2cff32ff2eff3a3a3aff40ff40c04444403f403e3a3a3a363636312c2c2223241e1e1e1e1eff24ff282024241e1e1e1e1eff232420a02828ff2c2cff3032322faf3232312c2c2c2c2cff30ffff3aff403f3e403a3a3a383a3cbc3dff41bdff48484848443f3e403a363636312c2c2c2c2cff2f303232ff323232312e32ff33ff3a3a3aff40ff4444403f3e403dffff48484848464848484848484844403c403f3eff4444403e3a3a3a3a3632312f303232b2303232312c2c2a2c2c2eae33af3636ffff403fffff4e4ccc48c849c746c647c74aca4bc746c647c748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand099 : SeedCover 303125000000 304166666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 768
      0x3e4036362a2c2c2c2cff30323231ff32312c3232ff36ff3a3a3a3aff403fff44443f3e403d40ff44ff484848483e4036362c2c2c2c2cff30323231ff3232312e3232ff3336ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484848484848484848483c403f3e40ff44443e3a3a3a312f30323232b23232312c2a2c2c2cff3033af363636ff3aff403f40ff44ff48484848383a3a3a3a3cbc3d403f3e403a312c2c2c2a2cff303232ff3232312c2c2828241e1e1e1e1c22a2232421ff28241e1e1e1e1eff24222325a1ff2c2cff323232312c32ff2eae363636ff3a3a3aff403f3e40ff40c044443e3a3a3a312f303232312c2c2c2c281e1e1e1e1eff2324202424ff2828242223241e1e1e1e1effff22ffff303232ff2faf3232312c2c2c2c2cff30ff363636ff3aff403f40403a3a3a383a3cbc3d403f3eff41bd44ff484848483a312c2c2c2c2cff303232ff323232312e32ff33363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f30323232b23232312c2c2c2c2aff3033afff3affffff48484848443f3e40383a3a3a3a3cbc3d403f3e403a363636312c2a2c2c2cff303232ff3232311e1e1e1e1eff2422232425a12828232421241e1e1e1e1c22a2ff28ff2c2c2c2cff323232312c32ff2eaeff3a3a3aff40ff40c04444403f403e3a3a3a363636312f303232312c2c2223241e1e1e1e1eff24ff22282024241e1e1e1e1eff2324ff2828ff2c2cff303232ff2faf3232312c2c2c2c2cff30ffff3aff403f3e403a3a3a383a3cbc3dff41bdff48484848443f3e403a363636312c2c2c2c2cff303232ff323232312e32ff33ff3a3a3aff40ff4444403f3e403dffff48484848484848484848484844403c403f3eff4444403e3a3a3a3a3632312f303232b2303232312c2c2a2c2cff33af3636ffff403fffff4848484844403c403f3eff4444403e3a3a3a3a3632312f3032ff303232312c2c2a2c2cffff3636ffff403fffff4e4ccc47c748c849c746c647c74aca4bc746c647c748c849c746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup04 : SeedCover 283333333333 304166666666 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand080 certifiedBand081) (SeedCover.join certifiedBand082 (SeedCover.join certifiedBand083 certifiedBand084))) (SeedCover.join (SeedCover.join certifiedBand085 certifiedBand086) (SeedCover.join certifiedBand087 (SeedCover.join certifiedBand088 certifiedBand089)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand090 certifiedBand091) (SeedCover.join certifiedBand092 (SeedCover.join certifiedBand093 certifiedBand094))) (SeedCover.join (SeedCover.join certifiedBand095 certifiedBand096) (SeedCover.join certifiedBand097 (SeedCover.join certifiedBand098 certifiedBand099)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand100 : SeedCover 304166666666 305208333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 780
      0x3e4036362a2c2c2c2cff30323231ff32312c3232ff36ff3a3a3a3aff403fff44443f3e403a3a383a3aff3d40ff44ff484848483e4036362c2c2c2c2cff30323231ff3232312e3232ff3336ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484848484848484848483c403f3e40ff44443e3a3a3a312f30323232b23232312c2a2c2c2cff3033af363636ff3aff403f40ff44ff48484848383a3a3a3a3cbc3d403f3e403a312c2c2c2a2cff303232ff3232312c2c2828241e1e1e1e1c22a2232421ff28241e1e1e1e1eff24222325a1ff2c2cff323232312c32ff2eae363636ff3a3a3aff403f3e40ff40c04444403a3a3a312f303232312c2c2c2c281e1e1e1e1eff2324202424ff2828242223241e1e1e1e1effff24ffff303232ff2faf3232312c2c2c2c2cff30ff363636ff3aff403f40403a3a3a383a3cbc3d403f3eff41bd44ff484848483a312c2c2c2c2cff303232ff323232312e32ff33363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f30323232b23232312c2c2c2c2aff3033afff3affffff48484848443f3e40383a3a3a3a3cbc3d403f3e403a363636312c2a2c2c2cff303232ff3232311e1e1e1e1eff2422232425a12828232421241e1e1e1e1c22a2ff28ff2c2c2c2cff323232312c32ff2eaeff3a3a3aff40ff40c04444403f40403a3a3a363636312f303232312c2c2223241e1e1e1e1eff24ff24282024241e1e1e1e1eff2324ff2828ff2c2cff303232ff2faf3232312c2c2c2c2cff30ffff3aff403f3e403a3a3a383a3cbc3dff41bdff48484848443f3e403a363636312c2c2c2c2cff303232ff323232312e32ff33ff3a3a3aff40ff4444403f3e403dffff48484848484848484848484844403c403f3eff4444403e3a3a3a3a3632312f303232b2303232312c2c2a2c2cff33af3636ffff403fffff4848484844403a383a3a3a3cbc403f3eff4444403e3a3a3a3a3632312f3032ff303232312c2c2a2c2cffff3636ffff403fffff4e4ccc47c748c849c746c647c74aca4bc746c647c748c849c746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand101 : SeedCover 305208333333 306250000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 804
      0x3e4036362c2c2c2c2cff30323231ff32312e32322eae36ff3a3a3a3aff403fff44443f3e403a3a383a3aff3d40ff44ff484848483e4036362c2c2c2c2cff30323231ff3232312e3232ff36ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484848484848484848483c403f3e40ff44443e3a3a3a312f303232ff3232312c2a2c2c2cff3033af363636ff3aff403f40ff44ff48484848383a3a3a3a3cbc3d403f3e403d403f3e403a312c2c2c2c2cff303232ff3232312c2c2828241e1e1e1e1c22a2232421ff28241e1e1e1e1eff24222325a1ff2c2cff323232312e32ff2eae363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f303232312c2c2c2c281e1e1e1e1eff2324202424ff2828242223241e1e1e1e1effff24ffff303232ff2faf3232312c2c2c2c2cff30ff363636ff3aff403f40403a403f40403a3a3a383a3cbc3d403f3eff3cbc41bd44ff484848483a312c2c2c2c2cff303232ff323232312e32ff363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f303232ff3232312c2c2c2c2aff3033afff3affffff48484848443f3e40383a3a3a3a3cbc3d403f3e403d403f3e403a363636312c2c2c2c2cff303232ff3232311e1e1e1e1eff2422232425a12828232421241e1e1e1e1c22a2ff28ff2c2c2c2cff323232312e32ff2eaeff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f303232312c2c2223241e1e1e1e1eff24ff24282024241e1e1e1e1eff2324ff2828ff2c2cff303232ff2faf3232312c2c2c2c2cff30ffff3aff403f40403a403f3e403a3a3a383a3cbc3dff3cbc41bdff48484848443f3e403a363636312c2c2c2c2cff303232ff323232312e32ffff3a3a3aff40ff4444403f3e403dffff48484848484848484848484844403c403f3eff4444403e3a3a3a3a3632312f3032ff303232312c2c2a2c2cff33af3636ffff403fffff4848484844403a383a3a3a3cbc403f3eff4444403e3a3a3a3a3632312f3032ff2f303232312c2c2a2c2cffff3636ffff403fffff4e4ccc47c748c849c746c647c74aca4bc746c647c748c849c746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand102 : SeedCover 306250000000 307291666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 896
      0x3e4036362c2c2c2c2cff30323231ff32312c2c2c2c282421241e1e1e1c1eff23ff282223241e1e1e1e1eff24ff28ffff323232312e3232ff2eae36ff3a3a3a3aff403fff44443f3e403a3a383a3aff3d40ff44ff484848483e4036362c2c2c2c2cff30323231ff3232312e3232ff36ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484848484848484848483c403f3e40ff44443e3a3a3a312f303232ff3232312c2a2c2c2cff3033af363636ff3aff403f40ff44ff48484848383a3a3a3a3cbc3d403f3e403d403f3e403a312c2c2c2c2cff303232ff32322c2c2c2c2cff312c2c2828241e1e1e1e1cff232421ff28241e1e1e1e1eff24222325a1ff2c2cff323232312e32ff2eae363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f303232312c2c2c2c281e1e1e1e1eff24202424ff2828242223241e1e1e1e1effff24ffff2c2c2a2c2c30b03232ff2faf3232312c2c2c2c2cff30ff363636ff3aff403f40403a403f40403a3a3a383a3cbc3d403f3eff3cbc41bd44ff484848483a312c2c2c2c2cff303232ff323232312e32ff363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f303232ff3232312c2c2c2c2aff3033afff3affffff48484848443f3e40383a3a3a3a3cbc3d403f3e403d403f3e403a363636312c2c2c2c2cff303232ff32322c2c2c2c2cff311e1e1e1e1eff2422232425a12828232421241e1e1e1e1cffff28ff2c2c2c2cff323232312e32ff2eaeff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f303232312c2c2223241e1e1e1e1eff24ff24282024241e1e1e1e1eff24ff2828ff2c2cff2a2c2c2c2c30b03232ff2faf3232312c2c2c2c2cff30ffff3aff403f40403a403f3e403a3a3a383a3cbc3dff3cbc41bdff48484848443f3e403a363636312c2c2c2c2cff303232ff323232312e32ffff3a3a3aff40ff4444403f3e403dffff48484848484848484848484844403c403f3eff4444403e3a3a3a3a3632312f3032ff303232312c2c2a2c2cff33af3636ffff403fffff4848484844403a383a3a3a3cbc403f3eff4444403e3a3a3a3a3632312f3032323128241e1e1e1e1eff242223ff28241e1e1e1e1eff242024ff28ff2c2c2c2cff3032ff2faf303232312c2c2c2c2cffff3636ffff403fffff4e4ccc47c748c849c746c647c74aca4bc746c647c748c849c746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand103 : SeedCover 307291666666 308333333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 766
      0x3e4036362c2c2c2c2cff30323231ff32312c2c2c2c282421241e1e1e1c1eff23ff282528ffff323232312e3232ff2eae36ff3a3a3a3aff403fff44443f3e403a3a383a3aff3d40ff44ff484848483e4036363232312e3232ff36ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484848484848484848483c403f3e40ff44443e3a3a3a312f303232ff33363636ff3aff403f40ff44ff48484848383a3a3a3a3cbc3d403f3e403d403f3e403a312c2c2c2c2cff303232ff32322c2c2c2c2cff312c2c2828241e1e1e1e1cff232421ff2825ff2c2cff323232312e32ff2eae363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f303232312c2c2c2c281e1e1e1e1eff24202424ff282824ffff2c2c2a2c2c30b03232ff2faf3232312c2c2c2c2cff30ff363636ff3aff403f40403a403f40403a3a3a383a3cbc3d403f3eff3cbc41bd44ff484848483a323232312e32ff363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f303232ff33ff3affffff48484848443f3e40383a3a3a3a3cbc3d403f3e403d403f3e403a363636312c2c2c2c2cff303232ff32322c2c2c2c2cff31252828232421241e1e1e1e1cffff28ff2c2c2c2cff323232312e32ff2eaeff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f303232312c2c24282024241e1e1e1e1eff24ff2828ff2c2cff2a2c2c2c2c30b03232ff2faf3232312c2c2c2c2cff30ffff3aff403f40403a403f3e403a3a3a383a3cbc3dff3cbc41bdff48484848443f3e403a363636323232312e32ffff3a3a3aff40ff4444403f3e403dffff48484848484848484848484844403c403f3eff4444403e3a3a3a3a3632312f3032ff333636ffff403fffff4848484844403a383a3a3a3cbc403f3eff444440403a3a3a3a3632312f30323231282228241e1e1e1e1eff242024ff28ff2c2c2c2cff3032ff2faf303232312c2c2c2c2cffff3636ffff403fffff4e4ccc47c748c849c746c647c74aca4bc746c647c748c849c746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand104 : SeedCover 308333333333 309375000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 816
      0x3e4036362c2c2c2c2cff30323231ff30322c2c2c2c2cff2c2c2c2c282421241e1e1e1c1eff23ff282528ffff3232322c2c2c2c2cff312e3232ff2eae36ff3a3a3a3aff403f3dbd44443f3e403a3a3a3a3aff3d40ff44ff484848483e4036363232312e3232ff36ff3a3a3a3aff403fff44443f3e403d40ff44ff4848484848484848484848483c403f3e40ff44443e3a3a3a312f303232ff33363636ff3aff403f40ff44ff484848483a3a3a3a3a3cbc3d403f3e403d403f3e403a312c2c2c2c2cff303232ff3032322c2c2c2c2cff2c2c2828241e1e1e1e1cff232421ff2825ff2c2cff3232322c2c2c2c2cff312e32ff2eae363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f2c2c2a2c2c30b03232312c2c2c2c281e1e1e1e1eff24202424ff282824ffff2c2c2a2c2cff3232ff2faf3232312c2c2c2c2cff3033af363636ff3aff403f40403c403f40403a3a3a3a3a3cbc3d403f3eff3cbc41bd44ff484848483a323232312e32ff363636ff3a3a3aff403f3e40ff4444403d403f3eff44ff48484848464848443f3e403c40ff4444403f403e3a3a3a363636312f303232ff33ff3affffff48484848443f3e403a3a3a3a3a3cbc3d403f3e403d403f3e403a363636312c2c2c2c2cff303232ff3032322c2c2c2c2cff252828232421241e1e1e1e1cffff28ff2c2c2c2cff3232322c2c2c2c2cff312e32ff2eaeff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f2a2c2c2c2c30b03232312c2c24282024241e1e1e1e1eff24ff2828ff2c2cff2a2c2c2c2cff3232ff2faf3232312c2c2c2c2cff3033afff3aff403f40403c403f3e403a3a3a3a3a3cbc3dff3cbc41bdff48484848443f3e403a363636323232312e32ffff3a3a3aff40ff4444403f3e403dffff48484848484848484848484844403c403f3eff4444403e3a3a3a3a3632312f3032ff333636ffff403fffff4848484844403a383a3a3a3cbc403f3eff444440403a3a3a3a3632312f2c2c2c2a2c30b0323231282428241e1e1e1e1eff242024ff28ff2c2c2c2cff2c2c2c2a2cff32ff2faf303232312c2c2c2c2cff33af3636ffff403fff3cff4e4ccc47c748c849c746c647c74aca4bc746c647c748c849c746c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand105 : SeedCover 309375000000 310416666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 420
      0x3e403d403f3e4036362c2c2c2c2cff30323231ff32322c2c2c2c2cff312e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff3d40ff44ff4848484848484848484848483a3a3a3a3a3cbc3d403f3e403d403f3e403a312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ff363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f2c2c2a2c2c30b03232ff3232312c2c2c2c2cff3033af363636ff3aff403f40403c403f40403a3a3a3a3a3cbc3d403f3eff3cbc41bd44ff48484848464848443f3e403a3a3a3a3a3cbc3d403f3e403d403f3e403a363636312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ffff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f2a2c2c2c2c30b03232ff3232312c2c2c2c2cff3033afff3aff403f40403c403f3e403a3a3a3a3a3cbc3dff3cbc41bdff48484848484848484848484844403a383a3a3a3cbc403f3eff444440403a3a3a3a3632312f2c2c2c2a2c30b032ff303232312c2c2c2c2cff33af3636ffff403f40403a403fff3cbcff4e4ccc4748c84946c6474aca4b46c64748c84946c64d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand106 : SeedCover 310416666666 311458333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 404
      0x3e403d403f3e4036362c2c2c2c2cff30323231ff32322c2c2c2c2cff312e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff40ff44ff4848484848484848484848483a3a3a3a3aff403f3e403d403f3e403a312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ff363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f2c2c2a2c2c30b03232ff3232312c2c2c2c2cff3033af363636ff3aff403f40403c403f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848464848443f3e403a3a3a3a3aff403f3e403d403f3e403a363636312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ffff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f2a2c2c2c2c30b03232ff3232312c2c2c2c2cff3033afff3aff403f40403c403f3e403a3a3a3a3affff3cbc41bdff48484848484848484848484844403a3a3a3a3aff403f3eff444440403a3a3a3a3632312f2c2c2c2a2c30b032ff303232312c2c2c2c2cff33af3636ffff403f40403a403fff3cbcff4e4ccc48c849c74aca4bc748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand107 : SeedCover 311458333333 312500000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 404
      0x3e403d403f3e4036362c2c2c2c2cff30323231ff32322c2c2c2c2cff312e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff40ff44ff4848484848484848484848483a3a3a3a3aff403f3e403d403f3e403a312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ff363636ff3a3a3aff403f3e40ff40c03dbd4444403a3a3a312f2c2c2a2c2c30b03232ff3232312c2c2c2c2cff3033af363636ff3aff403f40403c403f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848484848443f3e403a3a3a3a3aff403f3e403d403f3e403a363636312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ffff3a3a3aff40ff40c03dbd4444403f40403a3a3a363636312f2a2c2c2c2c30b03232ff3232312c2c2c2c2cff3033afff3aff403f40403c403f3e403a3a3a3a3affff3cbc41bdff48484848484848484848484844403a3a3a3a3aff403f3eff444440403a3a3a3a3632312f2c2c2c2a2c30b032ff303232312c2c2c2c2cff33af3636ffff403f40403c403fff3cbcff4e4ccc48c849c74aca4bc748c849c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand108 : SeedCover 312500000000 313541666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 470
      0x3e403d403f383a3a3a3a3ebe4036362c2c2c2c2cff30323231ff32322c2c2c2c2cff312e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff4041bd44ff484848484448484848484848484848484848484848483a3a3a3a3aff403f3e403d403f3e403a312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ff363636ff3a3a3aff403f383a3a3a3a3ebe40ff40c03dbd4444403a3a3a312f2c2c2a2c2c30b03232ff3232312c2c2c2c2cff3033af363636ff3aff403a3a3a3a3aff3f40403c403f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848484848443f3e403a3a3a3a3aff403f3e403d403f3a383a3a3a3ebe403a363636312c2c2c2c2cff303232ff3232322c2c2c2c2cff312e32ffff3a3a3aff40ff40c03dbd4444403a3a3a3a3aff3f40403a3a3a363636312f2a2c2c2c2c30b03232ff3232312c2c2c2c2cff3033afff3aff403f40403c403f3e403a3a3a3a3affff3cbc41bdff4848484844484848484848484848484848484848484844403a3a3a3a3aff403f3eff3e444440403a3a3a3a3632312f2c2c2c2a2c30b032ff303232312c2c2c2c2cff33af3636ffff403a3a3a3a3aff3f40403c403fff3cbcff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand109 : SeedCover 313541666666 314583333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 464
      0x3e403d403f383a3a3a3a3ebe4036362c2c2c2c2cff30323231ff32322c2c2c2c2cff2e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff4041bd44ff484848484448484848484848484848484848484848483a3a3a3a3aff403f3e403d403f3e403a312c2c2c2c2cff303232ff3232322c2c2c2c2cff2e32ff363636ff3a3a3aff403f383a3a3a3a3ebe40ff40c03dbd4444403a3a3a312f2c2c2a2c2cff3232ff3232312c2c2c2c2cff3033af363636ff3aff403a3a3a3a3aff3f40403c403f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848484848443f3e403a3a3a3a3aff403f3e403d403f3a383a3a3a3ebe403a363636312c2c2c2c2cff303232ff3232322c2c2c2c2cff2e32ffff3a3a3aff40ff40c03dbd4444403a3a3a3a3aff3f40403a3a3a363636312f2a2c2c2c2cff3232ff3232312c2c2c2c2cff3033afff3aff403f40403c403f3e403a3a3a3a3affff3cbc41bdff4848484844484848484848484848484848484848484844403a3a3a3a3aff403f3eff3e444440403a3a3a3a3632312f2c2c2c2a2cff32ff303232312c2c2c2c2cff33af3636ffff403a3a3a3a3aff3f40403c403fff3cbcff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand110 : SeedCover 314583333333 315625000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 398
      0x3e403d403f383a3a3a3a3ebe40363632322c2c2c2c2cff2e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff4041bd44ff484848484448484848484848484848484848484848483a3a3a3a3aff403f3e403d403f3e403a3232322c2c2c2c2cff2e32ff363636ff3a3a3aff403f383a3a3a3a3ebe40ff40c03dbd4444403a3a3a312f2c2c2a2c2cff3232ff33363636ff3aff403a3a3a3a3aff3f40403c403f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848484848443f3e403a3a3a3a3aff403f3e403d403f3a383a3a3a3ebe403a3636363232322c2c2c2c2cff2e32ffff3a3a3aff40ff40c03dbd4444403a3a3a3a3aff3f40403a3a3a363636312f2a2c2c2c2cff3232ff33ff3aff403f40403c403f3e403a3a3a3a3affff3cbc41bdff4848484844484848484848484848484848484848484844403a3a3a3a3aff403f3eff40444440403a3a3a3a3632312f2c2c2c2a2cff32ff333636ffff403a3a3a3a3aff3f40403c403fff3cbcff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand111 : SeedCover 315625000000 316666666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 428
      0x383a3a3a3a3ebe403d403f383a3a3a3aff40363632322c2c2c2c2cff2e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff4041bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403d403f383a3a3a3a3ebe403a3232322c2c2c2c2cff2e32ff363636ff3a3a3aff403f383a3a3a3aff40ff40c03dbd4444403a3a3a312f2c2c2a2c2cff3232ff33363636ff3aff403a3a3a3a3aff40403c403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403d403f3a383a3a3aff403a3636363232322c2c2c2c2cff2e32ffff3a3a3aff40ff40c03dbd4444403a3a3a3a3aff40403a3a3a363636312f2a2c2c2c2cff3232ff33ff3aff403a3a3a3a3aff3f40403c403f3e403a3a3a3a3affff3cbc41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3eff40444440403a3a3a3a3632312f2c2c2c2a2cff32ff333636ffff403a3a3a3a3aff40403c403a3a3a3a3aff3fff3cbcff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand112 : SeedCover 316666666666 317708333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 428
      0x383a3a3a3a3ebe403d403f383a3a3a3aff40363632322c2c2c2c2cff2e3232ff36ff3a3a3a3aff403fff3dbd44443f3e403a3a3a3a3aff4041bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403d403f383a3a3a3a3ebe403a3232322c2c2c2c2cff2e32ff363636ff3a3a3aff403f383a3a3a3aff40ff40c03dbd4444403a3a3a312f2c2c2a2c2cff3232ff33363636ff3aff403a3a3a3a3aff40403c403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff3cbc41bd44ff48484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403d403f3a383a3a3aff403a3636363232322c2c2c2c2cff2e32ffff3a3a3aff40ff40c03dbd4444403a3a3a3a3aff40403a3a3a363636312f2a2c2c2c2cff3232ff33ff3aff403a3a3a3a3aff3f40403c403f3e403a3a3a3a3affff3cbc41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3eff40444440403a3a3a3a3632312f2c2c2c2a2cff32ff333636ffff403a3a3a3a3aff40403c403a3a3a3a3aff3fff3cbcff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand113 : SeedCover 317708333333 318750000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 236
      0x383a3a3a3a3ebe403d403fff44443f3e403a3a3a3a3aff4041bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403d403f383a3a3a3a3ebe40ff40c04444403c403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff41bd44ff48484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403d40ff40c04444403a3a3a3a3aff3f40403c403f3e403a3a3a3a3affff41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3eff40444440403c403a3a3a3a3aff3fffff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand114 : SeedCover 318750000000 319791666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 260
      0x383a3a3a3a3ebe403d403fff44443f3e403a3a3a3a3aff4041bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403a3a3a3a3aff3d403f383a3a3a3a3ebe40ff40c04444403a3a3a383a3cbc403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff41bd44ff48484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403a3a3a3a3aff3d40ff40c04444403a3a3a3a3aff3f40403a3a3a383a3cbc403f3e403a3a3a3a3affff41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3eff40444440403c403a3a3a3a3aff3fffff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand115 : SeedCover 319791666666 320833333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 294
      0x383a3a3a3a3ebe403a3a3a3a3aff3d403fff44443f40403a3a383a3aff403f3e403a3a3a3a3aff40ff41bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403a3a3a3a3aff3d403f383a3a3a3a3ebe40ff40c04444403a3a3a383a3cbc403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff41bd44ff48484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403a3a3a3a3aff3d40ff40c04444403a3a3a3a3aff3f40403a3a3a383a3cbc403f3e403a3a3a3a3affff41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3e403a3a3a3a3aff403f3eff40c0444440403a3a3a3a383cbc403a3a3a3a3aff3fffff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand116 : SeedCover 320833333333 321875000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 294
      0x383a3a3a3a3ebe403a3a3a3a3aff3d403fff44443f40403a3a383a3aff403f3e403a3a3a3a3aff40ff41bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403a3a3a3a3aff3d403f383a3a3a3a3ebe40ff40c04444403a3a3a383a3cbc403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff41bd44ff48484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403a3a3a3a3aff3d40ff40c04444403a3a3a3a3aff3f40403a3a3a383a3cbc403f3e403a3a3a3a3affff41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3e403a3a3a3a3aff403f3eff40c0444440403a3a3a3a383cbc403a3a3a3a3aff3fffff4e4ccc48c847c746c649c74aca4bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand117 : SeedCover 321875000000 322916666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 308
      0x383a3a3a3a3ebe403a3a3a3a3aff3d403fff44443f40403a3a383a3aff403f3e403a3a3a3a3aff40ff41bd44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f3e403a3a3a3a3aff3d403f383a3a3a3a3ebe40ff40c04444403a3a3a383a3cbc403a3a3a3a3aff3f40403a3a3a3a3aff403f3eff41bd44ff4848484846484848484848484848484848443f3e403a3a3a3a3aff403f3a383a3a3a3ebe403a3a3a3a3aff3d40ff40c04444403a3a3a3a3aff3f40403a3a3a383a3cbc403f3e403a3a3a3a3affff41bdff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3e403a3a3a3a3aff403f3eff40c0444440403a3a3a3a383cbc403a3a3a3a3aff3fffff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand118 : SeedCover 322916666666 323958333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 242
      0x383a3a3a3a3ebe403a3a3a3a3aff3d403fff44443f40403a3a383a3aff40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3ebe4040c04444403a3a3a383a3cbc403a3a3a3a3aff3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3ebe403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3f40403a3a3a383a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3e40c0444440403a3a3a3a383cbc403a3a3a3a3aff3fffff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand119 : SeedCover 323958333333 325000000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 246
      0x383a3a3a3a3ebe403a3a3a3a3aff3d403f40c044443f40403a3a383a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3ebe4040c04444403a3a3a383a3cbc403a3a3a3a3aff3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3ebe403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3f40403a3a3a383a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3e40c0444440403a3a3a3a383cbc403a3a3a3a3aff3fff41ff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup05 : SeedCover 304166666666 325000000000 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand100 certifiedBand101) (SeedCover.join certifiedBand102 (SeedCover.join certifiedBand103 certifiedBand104))) (SeedCover.join (SeedCover.join certifiedBand105 certifiedBand106) (SeedCover.join certifiedBand107 (SeedCover.join certifiedBand108 certifiedBand109)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand110 certifiedBand111) (SeedCover.join certifiedBand112 (SeedCover.join certifiedBand113 certifiedBand114))) (SeedCover.join (SeedCover.join certifiedBand115 certifiedBand116) (SeedCover.join certifiedBand117 (SeedCover.join certifiedBand118 certifiedBand119)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand120 : SeedCover 325000000000 326041666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 254
      0x383a3a3a3a3e3aba403a3a3a3a3aff3d403f40c044443b3f40403a3a383a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3e3aba4040c04444403a3a3a383a3cbc403a3a3a3a3aff3b3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3b3f40403a3a3a383a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3e3a40c0444440403a3a3a3a383cbc403a3a3a3a3aff3b3fff41ff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand121 : SeedCover 326041666666 327083333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 266
      0x383a3a3a3a3e3aba403a3a3a3a3aff3d403f40c044443a3a3a3a3aff3b3f40403a3a383a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3e3aba4040c04444403a3a3a383a3cbc403a3a3a3a3aff3b3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3b3f40403a3a3a383a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3a363a3a3a3e3aba40c0444440403a3a3a3a383cbc403a3a3a3a3aff3b3fff41ff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand122 : SeedCover 327083333333 328125000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 266
      0x383a3a3a3a3e3aba403a3a3a3a3aff3d403f40c044443a3a3a3a3aff3b3f40403a3a3a3a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3e3aba4040c04444403a3a3a3a3a3cbc403a3a3a3a3aff3b3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3b3f40403a3a3a3a3a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3a383a3a3a3e3aba40c0444440403a3a3a3a3a3cbc403a3a3a3a3aff3b3fff41ff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand123 : SeedCover 328125000000 329166666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 266
      0x383a3a3a3a3e3aba403a3a3a3a3aff3d403f40c044443a3a3a3a3aff3b3f40403a3a3a3a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3e3aba4040c04444403a3a3a3a3a3cbc403a3a3a3a3aff3b3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3b3f40403a3a3a3a3a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3a383a3a3a3e3aba40c0444440403a3a3a3a3a3cbc403a3a3a3a3aff3b3fff41ff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand124 : SeedCover 329166666666 330208333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 266
      0x383a3a3a3a3e3aba403a3a3a3a3aff3d403f40c044443a3a3a3a3aff3b3f40403a3a3a3a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3e3aba4040c04444403a3a3a3a3a3cbc403a3a3a3a3aff3b3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3b3f40403a3a3a3a3a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3a383a3a3a3e3aba40c0444440403a3a3a3a3a3cbc403a3a3a3a3aff3b3fff41ff4e4ccc48c847c746c649c74aca47c746c64bc748c847c746c649c74d4e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand125 : SeedCover 330208333333 331250000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 264
      0x383a3a3a3a3e3aba403a3a3a3a3aff3d403f40c044443a3a3a3a3aff3b3f40403a3a3a3a3a3cbc40ff4144ff484848484648484848484848484848484848484848483a3a3a3a3aff3d403f383a3a3a3a3e3aba4040c04444403a3a3a3a3a3cbc403a3a3a3a3aff3b3f40ff4144ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff3d4040c04444403a3a3a3a3aff3b3f40403a3a3a3a3a3cbcff41ff4848484846484848484848484848484848484848484844403a3a3a3a3aff3d403f3a383a3a3a3e3aba40c0444440403a3a3a3a3a3cbc403a3a3a3a3aff3b3fff41ff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand126 : SeedCover 331250000000 332291666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 248
      0x383a3a3a3a3e3aba403a3a3a3a3aff403fff44443a3a3a3a3aff3b3f40403a3a3a3a3aff40ff44ff484848484648484848484848484848484848484848483a3a3a3a3aff403f383a3a3a3a3e3aba40ff4444403a3a3a3a3aff403a3a3a3a3aff3b3f40ff44ff4848484846484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff40ff4444403a3a3a3a3aff3b3f40403a3a3a3a3affffff4848484846484848484848484848484848484848484844403a3a3a3a3aff403f3a383a3a3a3e3abaff444440403a3a3a3a3aff403a3a3a3a3aff3b3fffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand127 : SeedCover 332291666666 333333333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 248
      0x383a3a3a3a3e3aba403a3a3a3a3aff403fff44443a3a3a3a3aff3b3f40403a3a3a3a3aff40ff44ff484848484848484848484848484848484848484848483a3a3a3a3aff403f383a3a3a3a3e3aba40ff4444403a3a3a3a3aff403a3a3a3a3aff3b3f40ff44ff4848484848484848484848484848484848443f3a383a3a3a3e3aba403a3a3a3a3aff40ff4444403a3a3a3a3aff3b3f40403a3a3a3a3affffff4848484848484848484848484848484848484848484844403a3a3a3a3aff403f3a383a3a3a3e3abaff444440403a3a3a3a3aff403a3a3a3a3aff3b3fffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand128 : SeedCover 333333333333 334375000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 904
      0x2a281e1d201f1eff241e242423a3282828ff2d2c2eff3232302e2e2c2d2cffff28281e1a1a1a1a15ff201f1cff241d201f1e1eff2224ff2826ff2d2c2e2cff2e2e2c2d2cff323232ff363636ff3a3a3a3a383a3a3a3a3ebe3aba403a3a3a3a3aff403fff44443a3a3a3a3a3a3a3a3232322d2c2e2c281e1e1d201fff22242124ff22282628ffff2e2c2d2c2effff363636302e2e2c2d2cff281e2018141a1a1aff201fff24241e1e1d201fff24ff282828ff2d2c2e2aff3232ffff3aff3bb93f40403a3a3a3a3aff40ff44ff484848484848484848484848484848484848484848483a3a3a3a3aff403f3636362d2c2e2a281e24241e1d201f1eff2423a3282828ffff3232302c2d2c2e2effff2c2e2c28281e1d201f1eff22241e1a1a151a1aff201f1cff24ff2826ff2dff2c2d2c2e2eff323232ffff3a3a3a3a383a3a3a3a3ebe3aba40ff4444403a3a3a3a3aff403a3a3a3a3a3a3a3a363632302c2d2c2e2eff2c2e2a28241f1e1e1d20ff241e201a1a1a1814ff201fff24ff282828ff2dff32ff3232322e2c28282421241e1e1d201fff22ff222826ff2d2cff2d2c2e2e2cffff36ff3aff3bb93f40ff44ff4848484848484848484848484848484848443f3a362d2c2e2e2cff2e2a2828241e1e1d201fff241e2423a32828ff2d2cff323230ff322c262828241c1e151a1a1a1aff201fff241e1d201f1eff22ff28ff2d2c2eff2c2e2e2c2dff3232ff3636ff3a3a3a3a383a3a3a3ebe3aba403a3a3a3a3aff40ff4444403a3a3a3a3a3a3a3a3a3232302c2e2e2c2dff2a2828241f1e201a18141a1aff20ff24241f1e1e1d20ffff2828ff2d2c2effff2c2e2e2c2dff323232262828241f1e1e1d20ff222421ff2228ff2d2c2e2cffff363636ffff3bb93f40403a3a3a3a3affffff4848484848484848484848484848484848484848484844403a3a3a3a3aff403f3a32322d2c2e2c262828241e1e1d201fff22241c1e1a1a1a151aff201fffff28ffff2e2c2d2c2eff32ff3636362e2e2c2d2cff282828241e24241e1e1d201fff23a328ff2d2c2e2aff323230ffff3a3a3a3a383a3a3a3ebe3abaff444440403a3a3a3a3aff403a3a3a3a3a3a3a3a3a3636363232302e2c2d2c2eff2d2c2e2a28282424201f1e1e1dff241f1e20141a1a1a18ff20ffff2828ffffff2e2c2d2c2eff3232322c2e2c262828222421241f1e1e1d20ffff2228ff2dffffffff3bb93fffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand129 : SeedCover 334375000000 335416666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1000
      0x2a281e1d201f1eff241c2424ff23282828ff2d2c2eff3232302e2e2c2d2cffff28281e1a1a1a1a161616121212110e10ffffff201f1c219d241d201f1e1eff222422a22826ff2d2c2e2cff2e2e2c2d2cff323232ff363636ff3a3a3a3a383a3a3a3a3ebe3aba403a3a3a3a3aff403fff44443a3a3a3a3a3a3a3a3232322d2c2e2c281e1e1d201fff2224212422a2282628ffff2e2c2d2c2effff363636302e2e2c2d2cff281e2018141616110e101210ff13ff1a1a1aff201fff1c24241e1e1d201fff24ff23282828ff2d2c2e2aff3232ffff3aff3bb93f40403a3a3a3a3aff40ff44ff484848484848484848484848484848484848484848483a3a3a3a3aff403f3636362d2c2e2a281c24241e1d201f1eff24ff23282828ffff3232302c2d2c2e2effff2c2e2c28281e1d201f1eff22241e1a1a12110e1012ff16161612ff1a1aff201f1c219d2422a22826ff2dff2c2d2c2e2eff323232ffff3a3a3a3a383a3a3a3a3ebe3aba40ff4444403a3a3a3a3aff403a3a3a3a3a3a3a3a363632302c2d2c2e2eff2c2e2a28241f1e1e1d20ff241e201a1a1a18141616101210110eff13ffff201fff1c24ff23282828ff2dff32ff3232322e2c28282421241e1e1d201fff2222a22826ff2d2cff2d2c2e2e2cffff36ff3aff3bb93f40ff44ff4848484848484848484848484848484848443f3a362d2c2e2e2cff2e2a2828241e1e1d201fff241c24ff232828ff2d2cff323230ff322c262828241c1e120e10121211ff161616ff1a1a1a1aff201f219d241e1d201f1eff2222a228ff2d2c2eff2c2e2e2c2dff3232ff3636ff3a3a3a3a383a3a3a3ebe3aba403a3a3a3a3aff40ff4444403a3a3a3a3a3a3a3a3a3232302c2e2e2c2dff2a2828241f1e201a181314161610110e1012ffff1a1aff20ff1c24241f1e1e1d20ffff232828ff2d2c2effff2c2e2e2c2dff323232262828241f1e1e1d20ff22242122a228ff2d2c2e2cffff363636ffff3bb93f40403a3a3a3a3affffff4848484848484848484848484848484848484848484844403a3a3a3a3aff403f3a32322d2c2e2c262828241e1e1d201fff22241c1e1a1a1a121212110e10ff161616ff1aff201f219d22a228ffff2e2c2d2c2eff32ff3636362e2e2c2d2cff282828241c24241e1e1d201fffff2328ff2d2c2e2aff323230ffff3a3a3a3a383a3a3a3ebe3abaff444440403a3a3a3a3aff403a3a3a3a3a3a3a3a3a3636363232302e2c2d2c2eff2d2c2e2a28282424201f1e1e1dff241f1e20110e101210ff13141616ff1a1a1a18ff20ff1cff232828ffffff2e2c2d2c2eff3232322c2e2c262828222421241f1e1e1d20ff22a228ff2dffffffff3bb93fffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand130 : SeedCover 335416666666 336458333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 808
      0x2a281e1d201f1eff241e2424ff282828ff2d2c2eff3232302e2e2c2d2cffff282821241d201f1e1eff2224ff2826ff2d2e2e2cff2e2e2c2d2cff323232ff363636ff3b3c3a3a383b3c3a3aff3aba403c3b3c3a3aff403eff44443b3a3a3b3c3b3a3a3232322d2e2e2c281e1e1d201fff22242124ff282628ffff2e2c2d2c2effff363636302e2e2c2d2cff281e24241e1e1d201fff24ff282828ff2d2c2e2aff3232ffff3cff3bb940403c3a3a3c3bff40ff44ff484848484848484848484848484848484848484848483a3c3b3c3aff403e3636362d2c2e2a281e24241e1d201f1eff24ff282828ffff3232302c2d2c2e2effff2e2e2c28281e1d201f1eff22242124ff2826ff2dff2c2d2c2e2eff323232ffff3b3c3a3a383b3c3a3aff3aba40ff4444403b3c3a3a3cff403b3a3a3b3c3b3a3a363632302c2d2c2e2eff2c2e2a28241f1e1e1d20ff241e24ff282828ff2dff32ff3232322e2c28282421241e1e1d201fff22ff2826ff2d2eff2d2c2e2e2cffff36ff3cff3bb940ff44ff4848484848484848484848484848484848443e3a362d2c2e2e2cff2e2a2828241e1e1d201fff241e24ff2828ff2d2cff323230ff322c2628282421241e1d201f1eff22ff28ff2d2e2eff2c2e2e2c2dff3232ff3636ff3b3c3a3a383b3c3aff3aba403a3c3b3c3aff40ff4444403c3b3a3a3b3c3b3a3a3232302c2e2e2c2dff2a2828241e24241f1e1e1d20ffff2828ff2d2c2effff2c2e2e2c2dff323232262828241f1e1e1d20ff222421ff28ff2d2e2e2cffff363636ffff3bb940403b3c3a3a3cffffff4848484848484848484848484848484848484848484844403a3a3c3b3cff403e3a32322d2e2e2c262828241e1e1d201fff222421ff28ffff2e2c2d2c2eff32ff3636362e2e2c2d2cff282828241e24241e1e1d201fffff28ff2d2c2e2aff323230ffff3b3c3a3a383b3c3aff3abaff444440403c3b3c3a3aff403c3b3a3a3b3c3b3a3a3636363232302e2c2d2c2eff2d2c2e2a28282424201f1e1e1dff241eff2828ffffff2e2c2d2c2eff3232322e2e2c262828222421241f1e1e1d20ffff28ff2dffffffff3bb9ffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand131 : SeedCover 336458333333 337500000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 318
      0x383b3c3a3a3aba403c3b3c3a3aff403eff44443b3a3a3b3cff3b40403c3a3a3c3bff40ff44ff4a484948484a48494847484a48493b3c3a3a3cff403b3a3a3b3cff3b4040ff443e383b3c3a3a3aba403c3b3c3a3aff40ff4444ff484a48494649484a483a3c3b3c3aff403e383b3c3a3a3aba40ff4444403b3c3a3a3cff403b3a3a3b3cff3b40ff44ff49484a4a4849484a4a4849484a4a484948443e3a383b3c3a3aba403a3c3b3c3aff40ff4444403c3b3a3a3bff3b40403b3c3a3a3cffffff4a48494847484a48494444403c3b3c3a3aff403c3b3a3a3bff3b40ff44403e3a383b3c3a3aba403a3c3b3c3affffff484a48494649484a484949484a4844403a3a3c3b3cff403e3a383b3c3a3abaff444440403c3b3c3a3aff403c3b3a3a3bff3bffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand132 : SeedCover 337500000000 338541666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 318
      0x383b3c3a3a3aba403c3b3c3a3aff403eff44443b3a3a3b3cff3b40403c3a3a3c3bff40ff44ff4a484948484a48494847484a48493b3c3a3a3cff403b3a3a3b3cff3b4040ff443e383b3c3a3a3aba403c3b3c3a3aff40ff4444ff484a48494649484a483a3c3b3c3aff403e383b3c3a3a3aba40ff4444403b3c3a3a3cff403b3a3a3b3cff3b40ff44ff49484a4a4849484a4a4849484a4a484948443e3a383b3c3a3aba403a3c3b3c3aff40ff4444403c3b3a3a3bff3b40403b3c3a3a3cffffff4a48494847484a48494444403c3b3c3a3aff403c3b3a3a3bff3b40ff44403e3a383b3c3a3aba403a3c3b3c3affffff484a48494649484a484949484a4844403a3a3c3b3cff403e3a383b3c3a3abaff444440403c3b3c3a3aff403c3b3a3a3bff3bffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand133 : SeedCover 338541666666 339583333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=4)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 306
      0x383b3c3a3aff403c3b3c3a3aff403eff44443b3a3a3b3cff40403c3a3a3c3bff40ff44ff4a484948484a48494847484a48493b3c3a3a3cff403b3a3a3b3cff4040ff443e383b3c3a3aff403c3b3c3a3aff40ff4444ff484a48494649484a483a3c3b3c3aff403e383b3c3a3aff40ff4444403b3c3a3a3cff403b3a3a3b3cff40ff44ff49484a4a4849484a4a4849484a4a484948443e3a383b3c3aff403a3c3b3c3aff40ff4444403c3b3a3a3bff40403b3c3a3a3cffffff4a48494847484a48494444403c3b3c3a3aff403c3b3a3a3bff40ff44403e3a383b3c3aff403a3c3b3c3affffff484a48494649484a484949484a4844403a3a3c3b3cff403e3a383b3c3affff444440403c3b3c3a3aff403c3b3a3a3bffffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand134 : SeedCover 339583333333 340625000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 906
      0x383b3c3636362d2c2e2c2bff2e2c2628281c201f1e1eff2224212422a228ff2d2eff2c32323231b1363aba3aff403c3b3c3a3aff403eff44443636302c2e2a28282828242024241e1e1c201fffff23ff2d2fab2c2b2d2c2eff3232ff303436ff3b3a3a3b3cff40403c3a3a3c3bff40ff44ff4a484948484a48493b3a3a3b3cff40383a3a3b3cff40403a40383a3a3b3cff4040ff3cbc4444444448c847484a48493b3c3a3a3cff40362c2e2c2b2dff3232302d2c2e2a282828282024241c201f1e1eff24ff23ff2fabff30343636ff3b3a3a3b3cff4040ff443e383b3c36363232322b2d2c2e2cff2e2e2c262828222421241e1e1c201fff22a228ff2dff2c31b136363aba3aff403c3b3c3a3aff40ff4444ff484a484942443e3a3b3c393aff403d403e3a3b3c393aff40383b3c3a3aff40ff3dbd444446c649484a483a3c3b3c3aff403e383b3c36322e2c2b2d2cff282628282421241c201f1e1eff2222a2ff2d2e2e2cff2c323231b13636363aba3aff40ff4444403b3c3a3a3cff4032302a2024241f1e1e1c20ff24ff2328282828ff2d2c2e2fab2d2c2e2c2bff32ff3034363636ff3b3a3a3b3cff40ff44ff49484a4a4849484a4a4849484a4a484948443e3a383b3c36363636322b2d2c2e2cff2e2e2c28262828241e1c201f1eff22242122a2ff2dff2c323231b13abaff403a3c3b3c3aff40ff4444403c36363632302d2c2e2a24201f1e1e1cff242024ff2328282828ff2fab2e2c2b2d2cff32ff3034ff3b3a3a3bff40403b3c3a3a3cffffff4a48494444403c3b3a3a3bff403c383a3a3bff40403a403c383a3a3bff40ff3cbc444448c847484a48494444403c3b3c3a3aff403c36362a281e1e1c201fff24202424ff23282828ff2d2c2e2fab2d2c2e2c2bff323230ff303436ff3b3a3a3bff40ff44403e3a383b3c36363624201f1e1e1cff22242122a228262828ff2d2e2e2cff2c3232322c2b2d2c2eff31b1363abaff403a3c3b3c3affffff484a484944444244403e3a3a3b3c39ff403d403e3a3a3b3c39ff403a383b3c3affff3dbd46c649484a484949484a4844403a3a3c3b3cff403e3a383b3c363632322c2e2c2b2dff2c1e1e1c201fff2224212422a228262828ff2d2e2eff2c3231b136363abaffff444440403c3b3c3a3aff403c363232302e2a2824202424201f1e1e1cffff23282828ff2d2c2fab2b2d2c2e2cffff30343636ff3b3a3a3bffffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand135 : SeedCover 340625000000 341666666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1570
      0x383b3c3636362d2c2e2c2bff2e2c2628281c201f1e1eff22242124ff2228ff2d2eff3232322d2c2e2c2bff2e2c2628281c201f1e1eff22242124ff28ff2d2eff2c323232ff31b136ff3aff403c3b3c3a3aff403eff44443636302c2e2a28282828242024241e1e1c201fffffff2d2fab2c2b2d2c2eff3232302c2e2a28282828242024241e1e1c201fff23a3ff2dff2c2b2d2c2eff3232ff30b03436ff3a3a3b3cff40403c3a3a3c3bff40ff44ff4a484948484a48493436363632302d2c2e2a2824241c201f1e1eff2420ff282828ff2fab2e2c2b2d2cff3232302d2c2e2a2824241c201f1e1eff242023a3282828ffff2e2c2b2d2cff32ff30b0ff3a3a3b3cff40393a3a3b3c383a3a3b3cff39b940403a40383a3a3b3cff4040ff3cbc4444444448c847484a48493b3c3a3a3cff40362c2e2c2b2dff3232302d2c2e2a282828282024241c201f1e1eff24ffff2fab2c2e2c2b2dff3232302d2c2e2a282828282024241c201f1e1eff2423a3ffffff30b0343636ff3a3a3b3cff4040ff443e383b3c36363232322b2d2c2e2cff2e2e2c262828222421241e1e1c201fffff2228ff2dff3232322b2d2c2e2cff2e2e2c262828222421241e1e1c201fffff28ff2dff2cff31b13636ff3aff403c3b3c3a3aff40ff4444ff484a484942443e3a3b3c393aff403d403e3a3b3c393a3a3b3c393aff38b840383b3c363636362d2e2e2c28241f1e1e1c20ff222421ff22282628ffff3232322b2d2c2e2cff2d2e2e2c28241f1e1e1c20ff222421ff282628ffff2c3232322b2d2c2e2cffff31b1ff3aff40ff3dbd444446c649484a483a3c3b3c3aff403e383b3c36322e2c2b2d2cff282628282421241c201f1e1eff22ff22ff2d2e2e2cff3232322e2c2b2d2cff282628282421241c201f1e1eff22ffff2d2e2e2cff2c3232ff31b1363636ff3aff40ff4444403b3c3a3a3cff4032302a2024241f1e1e1c20ff24ff28282828ff2d2c2e2fab2d2c2e2c2bff3232302a2024241f1e1e1c20ff2423a328282828ff2d2c2eff2d2c2e2c2bff32ff30b034363636ff3a3a3b3cff40ff44ff49484a4a4849484a4a4849484a4a484948443e3a383b3c36363636322b2d2c2e2cff2e2e2c28262828241e1c201f1eff222421ff22ff2dff3232322b2d2c2e2cff2e2e2c28262828241e1c201f1eff222421ffff2dff2c3232ff31b1ffff403a3c3b3c3aff40ff4444403c36363632302d2c2e2a24201f1e1e1cff242024ff28282828ff2fab2e2c2b2d2cff3232302d2c2e2a24201f1e1e1cff24202423a328282828ffff2e2c2b2d2cff32ff30b034ff3a3a3bff40403b3c3a3a3cffffff4a48494444403c2d2c2e2c2bff3232302828282024241e1c201f1eff24ff28ff2d2c2e2a2fab2d2c2e2c2bff3232302828282024241e1c201f1eff2423a328ff2d2c2e2affff30b034363636ff3a3a3bff403c393a3a3b3c383a3a3bff39b940403a403c383a3a3bff40ff3cbc444448c847484a48494444403c3b3c3a3aff403c36362a281e1e1c201fff24202424ff282828ff2d2c2e2fab2d2c2e2c2bff3232302a281e1e1c201fff2420242423a3282828ff2d2c2eff2d2c2e2c2bff323230ff30b03436ff3a3a3bff40ff44403e3a383b3c36363624201f1e1e1cff222421ff2228262828ff2d2e2e2cff3232322c2b2d2c2eff24201f1e1e1cff222421ff28262828ff2d2e2e2cff2c3232322c2b2d2c2effff31b136ffff403a3c3b3c3affffff484a484944444244403e3a3a3b3c39ff403d403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2628282124201f1e1e1cff2224ff2228ff2d2e2e2cff3232322e2c2b2d2cff2628282124201f1e1e1cff2224ff28ff2d2e2e2cff2c3232ff31b136363636ffffff3dbd46c649484a484949484a4844403a3a3c3b3cff403e3a383b3c363632322c2e2c2b2dff2c1e1e1c201fff22242124ff2228262828ff2d2e2eff3232322c2e2c2b2dff2c1e1e1c201fff22242124ff28262828ff2d2e2eff2c32ff31b13636ffffff444440403c3b3c3a3aff403c363232302e2a2824202424201f1e1e1cffff282828ff2d2c2fab2b2d2c2e2cff3232302e2a2824202424201f1e1e1cff23a3282828ff2d2cff2b2d2c2e2cffff30b0343636ff3a3a3bffffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand136 : SeedCover 341666666666 342708333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1098
      0x383b3c3636362d2c2e2c2bff2e2c2628281c201f1e1eff2224212422a228ff2d2eff323232ff3136ff3aff403c3b3c3a3aff403eff44443636302c2e2a28282828242024241e201c201fffff23ff2dff2c2b2d2c2eff323230b03436ff3a3a3b3cff40403c3a3a3c3bff40ff44ff4a484948484a48493436363632302f2e2c2b2d2cff3232302d2c2e2a2824241c201f1e20ff2420ff23282828ffff2e2c2b2d2cff32ff30b0ff3a3a3b3cff40393a3a3b3c383a3a3b3cff39b940403c40383a3a3b3cff4040ff3cbc44444444ff47484a48493b3c3a3a3cff40362c2e2c2b2dff3232302d2c2e2a282828282024241c201f1e20ff24ff23ffff30b0343636ff3a3a3b3cff4040ff443e383b3c36363232322b2d2c2e2cff2e2e2c262828222421241e1e1c201fff22a228ff2dffff313636ff3aff403c3b3c3a3aff40ff4444ff484a484942443e3a3b3c393aff403d403e3a3b3c393a3a3b3c393aff38b840383b3c363636362d2e2e2c28241f1e1e1c20ff22242122a2282628ffff3232322b2d2c2e2cff2e3232322b2d2c2e2cffff31b1ff3aff40ff3dbd444446c6484a483a3c3b3c3aff403e383b3c36322e2c2b2d2cff282628282421241c201f1e1eff2222a2ff2d2e2e2cff3232ff31363636ff3aff40ff4444403b3c3a3a3cff4032302a2024241f1e201c20ff24ff2328282828ff2d2c2eff2d2c2e2c2bff3230b034363636ff3a3a3b3cff40ff44ff49484a4a4849484a4a4849484a4a484948443e3a383b3c36363636322b2d2c2e2cff2e2e2c28262828241e1c201f1eff22242122a2ff2dff3232ff31ffff403a3c3b3c3aff40ff4444403c36363632302d2c2e2a24201f1e201cff242024ff2328282828ffff2e2c2b2d2cff3230b034ff3a3a3bff40403b3c3a3a3cffffff4a48494444403c2d2c2e2c2bff3232302f2d2c2e2c2bff323230282828202424201c201f1eff24ff2328ff2d2c2e2affff30b034363636ff3a3a3bff403c393a3a3b3c383a3a3bff39b940403c403c383a3a3bff40ff3cbc4444ff47484a48494444403c3b3c3a3aff403c36362a281e201c201fff24202424ff23282828ff2d2c2eff2d2c2e2c2bff32323030b03436ff3a3a3bff40ff44403e3a383b3c36363624201f1e1e1cff22242122a228262828ff2d2e2e2cff3232322c2b2d2c2effff3136ffff403a3c3b3c3affffff484a484944444244403e3a3a3b3c39ff403d403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2628282124201f1e1e1cff222422a228ff2d2e2e2cff3232322e2c2b2d2cff2e3232ff31b136363636ffffff3dbd46c6484a484949484a4844403a3a3c3b3cff403e3a383b3c363632322c2e2c2b2dff2c1e1e1c201fff2224212422a228262828ff2d2e2eff32ff313636ffffff444440403c3b3c3a3aff403c363232302e2a2824202424201f1e201cffff23282828ff2d2cff2b2d2c2e2cff30b0343636ff3a3a3bffffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand137 : SeedCover 342708333333 343750000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1202
      0x383b3c3636362d2c2e2c2bff2e2c2628281c201f1e1eff22242124ff28ff2d2eff2c323232ff3136ff3aff403c3b3c3a3aff403eff44443636302c2e2a28282828242024241e201c201fffffff2d2fab2c2b2d2c2eff323230b03436ff3c3a3b3cff40403c3a3a3c3bff40ff44ff4a48493436363632302f2e2c2b2d2cff32ffff3a3a3b3cff40393a3a3b3cff4040ff3f4444444448c8484a48493436363632302f2e2c2b2d2cff3232302d2c2e2a2824241c201f1e20ff2420ff282828ff2fab2e2c2b2d2cff32ff30b0ff3c3a3b3cff3c40393a3a3b3c383a3a3b3cff39b94040ff44444444ff47484a48493b3c3a3a3cff40362c2e2c2b2dff3232302d2c2e2a282828282024241c201f1e20ff24ffff2fab30b0343636ff3c3a3b3cff4040ff443e383b3c36363232322b2d2c2e2cff2e2e2c262828222421241e1e1c201fffff28ff2dff2cff313636ff3aff403c3b3c3a3aff40ff4444ff484a484942443e3a3b3c393a3a3b3c393aff38b840383b3c363636362d2e2e2c28241f1e1e1c20ff222421ff282628ffff2c3232322b2d2c2e2cff2e3232322b2d2c2e2cffff31b1ff3a3db940ff444446c6484a4a3a3c3b3c3aff403e383b3c36322e2c2b2d2cff282628282421241c201f1e1eff22ffff2d2e2e2cff2c3232ff31363636ff3aff40ff4444403b3c3a3a3cff4032302a2024241f1e201c20ff24ff28282828ff2d2c2e2fab2d2c2e2c2bff3230b034363636ff3c3a3b3cff40ff44ff42443e3a3b3c383aff40383b3c363636362e3232322b2d2c2e2cffffff3aff403ebe4444ff49484a4a4849484a4a4849484a4a48494444403c2d2c2e2c2bff3232302fff34363636ff3a3a3bff403c393a3a3bff40ff3f444448c8443e3a383b3c36363636322b2d2c2e2cff2e2e2c28262828241e1c201f1eff222421ffff2dff2c3232ff31ffff403a3c3b3c3aff40ff4444403c36363632302d2c2e2a24201f1e201cff242024ff28282828ff2fab2e2c2b2d2cff3230b034ff3c3a3bff40403b3c3a3a3cffffff4a48494444403c2d2c2e2c2bff3232302f2d2c2e2c2bff323230282828202424201c201f1eff24ff28ff2d2c2e2a2fabff30b034363636ff3c3a3bff3c403c393a3a3b3c383a3a3bff39b940ff4444ff47484a48494444403c3b3c3a3aff403c36362a281e201c201fff24202424ff282828ff2d2c2e2fab2d2c2e2c2bff32323030b03436ff3c3a3bff40ff44403e3a383b3c36363624201f1e1e1cff222421ff28262828ff2d2e2e2cff2c3232322c2b2d2c2effff3136ffff403a3c3b3c3affffff484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2628282124201f1e1e1cff2224ff28ff2d2e2e2cff2c3232322e2c2b2d2cff2e3232ff31b136363636ff3db9ff46c6484a484944444244403e3a3a3b3c38ff403a383b3c322e2c2b2d2cff2e3232ff36363636ffff3ebeff49484a4a44403a3a3c3b3cff403e3a383b3c363632322c2e2c2b2dff2c1e1e1c201fff22242124ff28262828ff2d2e2eff2c32ff313636ffffff444440403c3b3c3a3aff403c363232302e2a2824202424201f1e201cffff282828ff2d2c2fab2b2d2c2e2cff30b0343636ff3c3a3bffffff4ec748c847c746c649c74aca47c746c64bc748c847c746c649c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand138 : SeedCover 343750000000 344791666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 278
      0x484a48493436363632302f2e2c2b2d2cff3232302f2e2c2b2d2cff32ff30b0ff3c3a3b3cff3c40393a3a3b3c383a3a3b3cff39b940403fbf44444444ff47484a4a4942443e3a3b3c393a3a3b3c393aff38b840383b3c363636362c3232322b2d2c2e2cff2e3232322b2d2c2e2cffff31b1ff3a3db940ff3e444446c6484a4a4849484a4a48494444403c2d2c2e2c2bff3232302f2d2c2e2c2bff3232302fff30b034363636ff3c3a3bff3c403c393a3a3b3c383a3a3bff39b9403fbf4444ff47484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2c3232322e2c2b2d2cff2e3232ff31b136363636ff3db9ff3e46c6484a4a494e48c84746c6494aca4746c64b48c84746c6494e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand139 : SeedCover 344791666666 345833333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 296
      0x484a48493436363632302f2e2c2b2d2cff3232302f2e2c2b2d2cff32ff30b0ff3c3a3b3cff3c40393a3a3b3c383a3a3b3cff39b940403fbf44444444ff47484a484947484a4a4942443e3a3b3c393a3a3b3c393aff38b840383b3c363636362c3232322b2d2c2e2cff2e3232322b2d2c2e2cffff31b1ff3a3db940ff3e444446c6484a4a4849484a4a4849484a4a48494444403c2d2c2e2c2bff3232302f2d2c2e2c2bff3232302fff30b034363636ff3c3a3bff3c403c393a3a3b3c383a3a3bff39b9403fbf4444ff47484a484947484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2c3232322e2c2b2d2cff2e3232ff31b136363636ff3db9ff3e46c6484a4a494e48c846c647c7494aca46c647c74b48c846c647c7494e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup06 : SeedCover 325000000000 345833333333 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand120 certifiedBand121) (SeedCover.join certifiedBand122 (SeedCover.join certifiedBand123 certifiedBand124))) (SeedCover.join (SeedCover.join certifiedBand125 certifiedBand126) (SeedCover.join certifiedBand127 (SeedCover.join certifiedBand128 certifiedBand129)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand130 certifiedBand131) (SeedCover.join certifiedBand132 (SeedCover.join certifiedBand133 certifiedBand134))) (SeedCover.join (SeedCover.join certifiedBand135 certifiedBand136) (SeedCover.join certifiedBand137 (SeedCover.join certifiedBand138 certifiedBand139)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand140 : SeedCover 345833333333 346875000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 416
      0x484a48493436363632302f2e2c2b2d2cff32ffff3c3a3b3cff40393a3a3b3cff40403436363632302f2e2c2b2d2cff3232302f2e2c2b2d2cff32ff30b0ff3c3a3b3cff3c40393a3a3b3c383a3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c393a3a3b3c393aff38b840383b3c363636362e3232322b2d2c2e2cff2e3232322b2d2c2e2cffff31b1ff3a3db9403e3a3b3c393aff40383b3c363636362e3232322b2d2c2e2cffffff3aff40ff3ebe444446c6484a4a4849484a4a4849484a4a48494444403c2d2c2e2c2bff3232302fff34363636ff3c3a3bff403c393a3a3bff40403c2d2c2e2c2bff3232302f2d2c2e2c2bff3232302fff30b034363636ff3c3a3bff3c403c393a3a3b3c383a3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2e3232322e2c2b2d2cff2e3232ff31b136363636ff3db9403e3a3a3b3c39ff403a383b3c322e2c2b2d2cff2e3232ff36363636ffffff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand141 : SeedCover 346875000000 347916666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=7)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 416
      0x484a48493436363632302f2e2c2b2d2cff32ffff3c3a3b3cff40393a3a3b3cff40403436363632302f2e2c2b2d2cff3230b0ff3c3a3b3cff3c40393a3a3b3c383a3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c393a3a3b3c393aff38b840383b3c363636362e3232322b2d2c2e2cffff31ff3a3db9403e3a3b3c393aff40383b3c363636362e3232322b2d2c2e2cffffff3aff40ff3ebe444446c6484a4a484444403a3b3c383aff403a3b3c393aff40ff4444ff4349484a4a48494444403c383a3a3bff403c393a3a3bff40ff44444842c24a4a48494444403c2d2c2e2c2bff3232302fff34363636ff3c3a3bff403c393a3a3bff40403c2d2c2e2c2bff3232302f30b034363636ff3c3a3bff3c403c393a3a3b3c383a3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2b2d2cff2e3232ff3136363636ff3db9403e3a3a3b3c39ff403a383b3c322e2c2b2d2cff2e3232ff36363636ffffff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand142 : SeedCover 347916666666 348958333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 962
      0x484a48493436363632302f2e2c2a2d2cff32ffff3c3a3b3cff40393a3a3b3cff40403436363632302f2e2c2a2d2cff3230b0ff3c3a3b3cff3c40393a3a3b3c383a3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c393a3a3b3c393aff38b840383b3c363636362e3232322a2d2c2e2cffff31ff3a3db9403e3a3b3c393aff40383b3c363636362e3232322a2d2c2e2cffffff3aff40ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e1e1a201fff24201d201f1effff2828ff2dff2c1f1e201a1a181212110e10ff1210110c0c0c0804080508ff0cff12ff141616ff1aff20ff241e201a1a1a1a0f10121211ff0e10121211ff161616ffff201fff2424ff28282828ff2d2c2eff32ff34363638b83aff403a3b3c393aff40ff44444444403a3b3c3632302c2e2e282824241e1e1a201fff24201816160e10121211ff0c0c0c0c0804080508ffff12121011ff14ff1a1a1aff201f1effff2828ff2dff2c1f1e201a1a181212110e10ff1210110c0c0c0804080508ff0cff12ff141616ff1aff20ff241e201a1a1a1a0f10121211ff100e10121211ff161616ffff201fff2424ff28282828ff2d2c2eff32ff343636ff3aff403a3b3c393aff40ff4444ff43c349484a4a48494444403c383a3a3bff403c363636322e2e2c282628282224201e161616101212110fff101212110e138fff1a1a1a1aff201fff241e1a161616110c0804080508ff0c0c0cff101212ff110f101212ffff1a1a1aff201f1effffff2dff2c28281f1e1e1a1a1a16101212110804080508ff0c0c0c0cffff101212110fff1616ff1aff20ff241e201d201fff2424ff2828ff2d2e2eff3232ff36ff3a3a3bff40ff44444444403c383a3a3bff403c363636322e2e2c282628282224201e161616101212110fff101212110effff1a1a1a1aff201fff241e1a161616110c0804080508ff0c0c0cff101212ff110f101212ffff1a1a1aff201f1effffff2dff2c28281f1e1e1820ff241e201d201fff2424ff2828ff2d2e2eff3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403c2d2c2e2c2aff3232302fff34363636ff3c3a3bff403c393a3a3bff40403c2d2c2e2c2aff3232302f30b034363636ff3c3a3bff3c403c393a3a3b3c383a3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a383b3c322e2c2a2d2cff2e3232ff3136363636ff3db9403e3a3a3b3c39ff403a383b3c322e2c2a2d2cff2e3232ff36363636ffffff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand143 : SeedCover 348958333333 349479166666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1080
      0x484a48493436363632302f2e2c2a2d2cff32ff30ff3c3a3b3cff40393a3a3b3cff40403436363632302f2e2c2a2d2cff32ffff3c3a3b3cff40393a3a3b3cff40403c40393a3a3b3cff4040ff3fbd3cbc444444443c40393a3a3b3c383a3a3b3cff39b94040ff444444443c40383a3a3b3cff4040ff44444444ff40c041c147484a484947484a4a4942443e3a3b3c393aff403a40ff444442443e3a3b3c393a3a3b3c393aff38b8403d40ff444442443e3a3b3c393aff403d403e3a3b3c393aff40383b3c363636362e3232322a2d2c2e2cffffff3aff403e3a3b3c393aff40383b3c363636362e3232322a2d2c2e2cff31afff3aff40ff3dbd3ebe444446c640c041c1484a4a484444403a3b3c3632302c2e2e282824241e1e1a201fff24201d201f1effff2828ff2d2cac2c1f1e201d20ff1d241e201a1a1a1a0f10121211ff0e10121211ff1616161393ff201fff2424ff28282828ff2d2c2eff32ff34363638b83aff403a3b3c393aff40ff44444444403a3b3c3632302c2e2e282824241e1e1c201fff24201816160e10121211ff0c0c0c0c0804080508ffff12121011ff14ff141a1a1aff201f1effff2828ff2dff2c1f1e201a1a181212110e10ff1210110c0c0c0804080508ff0cff12ff141616ff141aff20ff241e201a1a1a1a100e10121211ff161616ffff201fff2424ff28282828ff2d2c2eff32ff343636ff3aff403a3b3c393aff40ff4444ff43c149484a4a48494444403c383a3a3bff403c363636322e2e2c282628282224201e161616101212110fff13ff1a1a1a1aff201fff241e1a161616110c0804080508ff0c0c0cff101212ff110f101212ff15931a1a1aff201f1effffff2dff2c28281f1e1e1a1a1a16101212110804080508ff0c0c0c0cffff101212110fff161615931aff20ff241e201d201fff2424ff2828ff2d2e2eff3232ff36ff3a3a3bff40ff44444444403c383a3a3bff403c363636322e2e2c282628282224201e161616101212110fff101212110effff121a1a1a1aff201fff241e18201f1e1c9cffff2dff2c28281f1e1e1a20ff241e201d201fff2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403c2d2c2e2c2aff3232302fff3034363636ff3c3a3bff403c393a3a3bff40403c2d2c2e2c2aff3232302fff34363636ff3c3a3bff403c393a3a3bff40403c403c393a3a3bff40ff3fbd3cbc44444444403c403c393a3a3b3c383a3a3bff39b940ff44444444403c403c383a3a3bff40ff4444ff40c041c147484a484947484a484944444244403e3a3a3b3c39ff403aff44444244403e3a3a3b3c393a3a3b3c39ff38b8403dff44444244403e3a3a3b3c39ff403d403e3a3a3b3c39ff403a383b3c322e2c2a2d2cff2e3232ff36363636ffff403e3a3a3b3c39ff403a383b3c322e2c2a2d2cff2e323231af36363636ffffff3dbd3ebe46c640c041c1484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand144 : SeedCover 349479166666 350000000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 988
      0x484a48493436363630ff3c3a3b3cff40393a3a3b3cff40403c40393a3a3b3cff4040ff3fbd444444443c40393a3a3b3c383a3a3b3cff39b94040ff444444443c40383a3a3b3cff4040ff44444444ff40c041c147484a484947484a4a4942443e3a3b3c393aff403a40ff444442443e3a3b3c393a3a3b3c393aff38b8403d40ff444442443e3a3b3c393aff403d403e3a3b3c393aff40383b3c3636363631ff3aff40ff3ebe444446c640c041c1484a4a484444403a3b3c3632302c2e2e282824241e1e1a201fff24201d201f1effff2828ff2d2cac2c1f1e201d20ff1d241e201a1a1a1a0f10121211ff131616160f10121211ff0e10121211ff161616ff139312ff201fff2424ff28282828ff2d2c2eff32ff34363638b83aff403a3b3c393aff40ff44444444403a3b3c3632302c2e2e282824241e1e1c201fff24201a16160e10121211ff0c0c0c0c0804080508ffff12121011ff1416160e10121211ff0c0c0c0c0804080508ffff12121011ff14ff14941a1a1aff201f1effff2828ff2dff2c1f1e201a1a1a1212110e10ff1210110c0c0c0804080508ff050cff12ff14161614941aff20ff241e201a1a1a1a120e10121211ff161616ffff201fff2424ff28282828ff2d2c2eff2a32ff343636ff3cff403a3b3c393aff40ff4444ff43c149484a4a48494444403c383a3a3bff403c363636322e2e2c282628282224201e161616101212110fff13ff1a1a1a1aff201fff241e1a161616110c080408050804840c0c0cff101212ff110f101212ffff151a1a1aff201f1effffff2d2bab2c28281f1e1e1a1a1a16101212110804080508ff0c0c0c0cffff101212110fff161616101212110804080508ff0c0c0c0cffff101212110fff1616ff15931aff20ff241e201d201fff2424ff2828ff2d2e2eff3232ff36ff3a3a3bff40ff44444444403c383a3a3bff403c363636322e2e2c282628282224201e161616101212110fff101212110eff16161610101212110eff139312921a1a1a1aff201fff241e1a201f1e1c9cffff2dff2c28281f1e1e1a20ff241e201d201fff2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403c3034363636ff3c3a3bff403c393a3a3bff40403c403c393a3a3bff40ff3fbd44444444403c403c393a3a3b3c383a3a3bff39b940ff44444444403c403c383a3a3bff40ff4444ff40c041c147484a484947484a484944444244403e3a3a3b3c39ff403aff44444244403e3a3a3b3c393a3a3b3c39ff38b8403dff44444244403e3a3a3b3c39ff403d403e3a3a3b3c39ff403a383b3c3136363636ffffff3ebe46c640c041c1484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand145 : SeedCover 350000000000 351041666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1076
      0x484a48493436363632302f2e2c2a2d2cff3230b0ff3c3a3b3cff40393a3a3b3cff40403c40393a3a3b3c383a3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c393a3a3b3c393aff38b8403d403e3a3b3c393aff40383b3c363636362e3232322a2d2e2e2cffff31ff3aff40ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e1e1a201fff24201d201f1effff2828ff2d2cac2c1f1e201d201f1e201a1a181212110e10ff1210110c0c0c0804080508ff0cff12ff141616ff141aff20ff1d9d241e201a1a1a1a0f10121211ff100e10121211138f161616ffff201fff2424ff28282828ff2d2c2eff32ff34363638b83cff403a3b3c363636362d2e2e2c28241f1e201d20ff24241f1e1e1a20ffff282828ffff2d32323228262828241f201e10110e101212ff161616ff1a1a1a1aff20ff241e1e1a201fff22ffff2d2e2e2cffffff393aff40ff44444444403a3b3c3632302c2e2e282824241e201c201fff24201a16160e10121211ff0c0c0c0c0804080508ffff12121011ff1614941a1a1aff201f1eff1eff2828ff2dff2c1f1e201a1a1a1212110e10ff1210110c0c0c0804080508ff0cff12ff16161614941aff20ff241e201a1a1a1a120e10121211ff161616ffff201fff2424ff28282828ff2d2c2e2c282d2c2eff2aaa32ff343636ff3cff403a3b3c393a3a3b3c393aff38b840ff4444ff43c349484a4a48494444403c393a3a3b3c383a3a3bff39b9403c363636322e2e2c2b2d2e2e2c282628282224201e161616101212110fff13ff1a1a1a1aff201fff241e1a161616110c0804080508ff0c0c0cff101212ff110f101212ffff151a1a1aff201f1effffff2dff2bab2c28281f1e1e1a1a1a16101212110804080508ff0c0c0c0cffff101212110fff1616ff151aff20219d241e201d201fff2424ff2828ff2d2e2eff3232ff36ff3a3a3bff40ff44444444403c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff13ffff201f1eff24ff28282828ffff323230282828201d201f1eff24241e1a201f1eff24ff28ff2d2c2e2e2cacff3436363638b83a3a3bff403c363636322e2e2c282628282224201e161616101212110fff10101212110e138fff1a1a1a1aff201fff241e1a161616110c0804080508ff0c0c0cff101212ff110f101212ff15951a1a1aff201f1e1e1a201f1eff1c9cffff2dff2c28281f1e1e1a20ff241e201d201fff2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403c2d2c2e2c2aff3232302f30b034363636ff3c3a3bff403c393a3a3bff40403c403c393a3a3b3c383a3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403d403e3a3a3b3c39ff403a383b3c322e2c2a2d2eff2e3232ff3136363636ffffff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand146 : SeedCover 351041666666 352083333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=15)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1272
      0x484a48493436363632302f2e2c2a2d2cff32ffff3c3a3b3cff3a40393a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff13ffffffff282828ffff2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393a3a3b3c383a3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c393a3a3b3c393aff38b8403c3b3c363636362d2e2e2c28241f1e1e1a20ff22241f201e1a1a1a161616120e10121211ffff1aff20ffff282628ffff323232282d2c2e2cffffff3a3aba3d403e3a3b3c393aff40383b3c363636362e3232322a2d2e2e2cffffff3a3db940ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e1e1c201fff24201d201f1effff2828ff2d2cac2c1f1e201d201f1e201a1a1a141aff20ff1d9d241e201a1a1a1a0f10121211ff100e10121211138f161616ffff201fff2424ff28282828ff2d2c2eff32ff34363638b83cff403a3b3c363636362d2e2e2c28241f1e201d20ff24241f1e1e1a20ffff282828ffff2d32323228262828241f201e12110e101212138f161616ff1a1a1a1aff20ff241e1e1a201fff22ffff2d2e2e2cffffff393aff40ff44444444403a3b3c3632302c2e2e282824241e201c201fff24201a16160e10121211ff0c0c0c0c0804080508ffff12121011ff16ff1a1a1aff201f1eff20ff2828ff2dff2f2c1f1e201a1a1a1212110e10ff1210110c0c0c0804080508ff0cff12ff161616ff1aff20ff241e201a1a1a1a120e10121211ff161616ffff201fff2424ff28282828ff2d2c2e2c2a2d2c2eff2aaa32ff343636ff3cff403a3b3c393a3a3b3c393aff38b840ff4444ff43c349484a4a48494444403c393a3a3b3c383a3a3bff39b9403c363636322e2e2c2b2d2e2e2c282628282224201e161616101212110fff13ff1a1a1a1aff201fff241e1a161616110c0804080508ff0c0c0cff101212ff110f101212ffff1a1a1aff201f1effffff2dff2bab2c28281f1e1e1a1a1a16101212110804080508ff0c0c0c0cffff101212110fff1616ff1aff20219d241e201d201fff2424ff2828ff2d2e2e2eae3232ff36ff3a3a3bff40ff44444444403c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff1013ffff201f1eff24ff28282828ffff323230282828201d201f1eff24241e1a201f1eff24ff28ff2d2c2e2e2cacff3436363638b83c3a3bff403c363636322e2e2c282628282224201e161616101212110fff12101212110e138fff1a1a1a1aff201fff241e1a151a1a1aff201f1e1e1a201f1eff1c9cffff2dff2c28281f1e1e1a20ff241e201d201fff2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403c2d2c2e2c2aff3232302fff34363636ff3c3a3bff3a403c393a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff13161616ff1a1a1aff201f1eff2424201d201f1eff24ff28ff2d2c2e2cffff36363636ff3c3a3b3cbc3b403c393a3a3b3c383a3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c393a3a3b3c39ff38b8403a3c3b3c322e2c282d2cff2628281212110e1012ff161616ff1a1a1a1aff201f201eff24201f1e1e1aff2224ff28ff2d2e2e2cff3232ff36363636ff3aba3d403e3a3a3b3c39ff403a383b3c322e2c2a2d2eff2e3232ff36363636ff3db9ff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand147 : SeedCover 352083333333 353125000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1274
      0x484a48493a40393a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff13ffffffff282828ffff2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393a3a3b3c362c2e2c282824201d201f1eff241a1a1a1a110f101212ff13161616ffff201f1e20ff24ff2828ff2dff3232302d2c2e2e282828281d201f1e20ff24241a201f1e1eff24ffff2cacff34363638b83c3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c3636323232281f201e1a1a1a1a161212110e1012ff1616ffff20ff241e1e1c201fff2224ff282628ff2d2e2e2cff2e2e2c28282824241f1e1e1c20ff241e201d201fffff28ff2dff2dff3636ff393a3a3b3c393aff38b8403c3b3c363636362d2e2e2c28241f1e1e1c20ff22241f201e1a1a1a161616120e10121211ffff1aff20ffff282628ffff323232282d2c2e2cffffff3a3aba3d403e3a3b3c393aff403d40ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e201c201fff24201d201f1effff2828ff2d2cac2c1f1e201d20ff1d241e201a1a1a1a0f10121211ff120e10121211138f161616ffff201fff2424ff28282828ff2d2c2e2c262d2c2eff2aaa32ff34363638b83cff403a3b3c363636362d2e2e2c28241f1e201d20ff24241f1e1e1c20ffff282828ffff2d32323228262828241f201e12110e101212138f161616ff1a1a1a1aff20ff241e1e1c201fff22ffff2d2e2e2cffffff393aff40ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2f2c2a2d2c2eff32ff30343636ff3cff403a3b3c393a3a3b3c393aff38b840ff4444ff43c349484a4a48494444403c393a3a3b3c383a3a3bff39b9403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2e2eae323231b136ff3a3a3bff40ff44444444403c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff1013ffff201f1eff24ff28282828ffff323230282828201d201f1eff24241e1c201f1eff24ff28ff2d2c2e2e2cacff3436363638b83c3a3bff403c363636322e2e2c2b2d2e2e2c282628282224201e161616101212110fff12101212110e138fff1a1a1a1aff201fff241e1c201f1e1c9cffff2dff2bab2c28281f1e1e1c20ff241e201d201fff2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403a403c393a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff13161616ff1a1a1aff201f1eff2424201d201f1eff24ff28ff2d2c2e2cffff36363636ff3c3a3b3cbc3b403c393a3a3b3c36362e281e1e1a201fff24201d201f1eff2424ff282828ff2d2c2e2cac2d2c2e2c28282824241e201d201fff2420161612110f1012ff1316ff1a1a1a1aff201f1effff28ffff323230ff343638b83c3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c36363624201f1e201dff2424201f1e1e1cffff28282828ff2d2e2e2cff2d3232322c282824201f201e161616121212110e10ffff1a1a1a1affff241f1e1e1c20ff22ff2826ff2d2e2effff36ff393a3a3b3c39ff38b8403a3c3b3c322e2c282d2cff2628281212110e1012ff161616ff1a1a1a1aff201f201eff24201f1e1e1cff2224ff28ff2d2e2e2cff3232ff36363636ff3aba3d403e3a3a3b3c39ff403dff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand148 : SeedCover 353125000000 354166666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1278
      0x484a48493a40393a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff13ffffffff282828ffff2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393a3a3b3c362c2e2c282824201d201f1eff241a1a1a1a110f101212ff0e13161616ffff201f1e20ff24ff2828ff2dff3232302d2c2e2e282828281d201f1e20ff24241a201f1e1eff24ffff2cacff34363638b83c3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c3636323232281f201e1a1a1a1a161212110e1012138f1616ffff20ff241e201c201fff2224ff282628ff2d2e2e2cff2e2e2c28282824241f1e201c20ff241e201d201fffff28ff2dff2dff3636ff393a3a3b3c393aff38b8403c3b3c363636362d2e2e2c28241f1e201c20ff22241f201e1a1a1a161616120e10121211ffff1aff20ffff282628ffff323232282d2c2e2cffffff3a3aba3d403e3a3b3c393aff403d40ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e201c201fff24201d201f1eff1eff2828ff2d2cac2c1f1e201d20ff241e201a1a1a1a0f10121211ff1213161616ffff201fff2424ff28282828ff2d2c2e2c282d2c2eff2aaa32ff34363638b83cff403a3b3c363636362d2e2e2c28241f1e201d20ff24241f1e201c20ffff282828ffff2d32323228262828241f201e12110e101212138f161616ff1a1a1a1aff20ff241e201c201fff22ffff2d2e2e2c2babffff393aff40ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2c2eff3232302f2c2a2d2c2eff32ff30b0343636ff3cff3a403a3b3c393a38b840ff4444ff43c349484a4a48494444403c393a3a3bff39403c363636322e2e2c2a2dff2e3232322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff44444444403c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff1213ffff201f1eff24ff28282828ffff2a323230282828201d201f1eff2424201c201f1eff24ff28ff2d2c2e2e2cacff3436363638b83c3a3bff403c363636322e2e2c2b2d2e2e2c282628282224201e16161612101212110e138fff1a1a1a1aff201fff24201c201f1effffff2dff2bab2c28281f1e201c20219d241e201d201fff2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403a403c393a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff13161616ff1a1a1aff201f1eff2424201d201f1eff24ff28ff2d2c2e2cffff36363636ff3c3a3b3cbc3b403c393a3a3b3c36362e281e1e1a201fff24201d201f1eff2424ff282828ff2d2c2e2cac2d2c2e2c28282824241e201d201fff2420161612110f1012ff0e1316ff1a1a1a1aff201f1effff28ffff323230ff343638b83c3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c36363624201f1e201dff2424201f1e201cffff28282828ff2d2e2e2cff2d3232322c282824201f201e161616121212110e10138fff1a1a1a1affff241f1e201c20ff22ff2826ff2d2e2effff36ff393a3a3b3c39ff38b8403a3c3b3c322e2c282d2cff2628281212110e1012ff161616ff1a1a1a1aff201f201eff24201f1e201cff2224ff28ff2d2e2e2cff3232ff36363636ff3aba3d403e3a3a3b3c39ff403dff3ebe46c6484a4a494ec746c647c74aca46c647c74bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand149 : SeedCover 354166666666 355208333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1330
      0x484a48493c40393a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff1013ffffff23a3282828ffff2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a110f101212ff1013161616ffff201f1e20ff2423a32828ff2dff3232302d2c2e2e282828281d201f1e20ff24241c201f1e20219d24ffff2cacff34363638b83c3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c3636323232281f201e1a1a1a1a161212110e1012138f1616ffff20ff241e201c201fff2224ff22282628ff2d2e2e2cff2e2e2c28282824241f1e201c20ff241e201d201fff1eff28ff2dff2dff3636ff393a3a3b3c393aff38b8403c3b3c363636362d2e2e2c28241f1e201c20ff22241f201e1a1a1a161616120e10121211138fff1aff20ffff22282628ffff3232322a2d2c2e2cffffff3a3aba3d403e3a3b3c393aff403d40ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d24201d201f1eff1eff2828ff2d2cac2c1f1e201d20ff241e201a1a1a1a0f10121211ff1213161616ffff201fff242423a328282828ff2d2c2e2c282d2c2eff2aaa32ff34363638b83cff403a3b3c363636362d2e2e2c28241f1e201d20ff1e24241f1e201c20219dff282828ffff2d3232322b2d2e2e2c28262828241f201e12110e101212138f161616ff1a1a1a1aff20ff241e201c201fff22ff22ff2d2e2e2cff2babffff393a3a3b3c393aff38b840ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2c2eff3232302f2c2a2d2c2eff32ff30b0343636ff3cff3c403a3b3c393aff40ff4444ff43c349484a4a48494444403c393a3a3bff403c363636322e2e2c2a2dff2e3232322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff1213ffff201f1eff2423a328282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e2424201c201f1e219d24ff28ff2d2c2e2e2cacff3436363638b83c3a3bff39b9403c363636322e2e2c2b2d2e2e2c282628282224201e16161612101212110e138fff1a1a1a1aff201fff24201c201f1effff22ff2dff2bab2c28281f1e201c20219d241e201d201fff1e2424ff2828ff2d2e2eff2d3232ff36ff393a3a3bff40ff444448c842c24a4a48494444403c403c393a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff1013161616ff1a1a1aff201f1eff2424201d201f1eff2423a328ff2d2c2e2cffff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff2424ff282828ff2d2c2e2cac2d2c2e2c28282824241e201d201fff2420161612110f1012ff101316ff1a1a1a1aff201f1eff23a328ffff323230ff343638b83c3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c36363624201f1e201dff1e2424201f1e201cffff28282828ff2d2e2e2cff2d3232322c282824201f201e161616121212110e10138fff1a1a1a1affff241f1e201c20ff22ff222826ff2d2e2effff36ff393a3a3b3c39ff38b8403a3c3b3c322e2c2a2d2cff2628281212110e1012138f161616ff1a1a1a1aff201f201eff24201f1e201cff2224ff2228ff2d2e2e2cff3232ff36363636ff3aba3d403e3a3a3b3c39ff403dff3ebe46c6484a4a494ec746c647c74a49c746c647c7464bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand150 : SeedCover 355208333333 356250000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1494
      0x484a48493c40393a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff13ffffff24241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff1013ffffffff23a3282828ffff2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a110f101212ff1213161616ffff201f1e20ff2423a32828ff2dff3232302d2c2e2e282828281d201f1e20ff24241c201f1e20219d24ffff2cacff34363638b83c3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c3636323232281f201e1a1a1a1a161212110e1012138f1616ffff20ff241e201c201fff2224ff22282828ff2d2e2e2cff2e2e2c28282824241f1e201c20ff241e201d201fff1eff28ff2dff2dff3636ff393a3a3b3c393aff38b8403c3b3c363636362d2e2e2c28241f1e201c20ff22241f201e1a1a1a161616120e10121211138fff1aff20ff241f1e201c20ff22241f201e1a1a1a161616120e10121211ffff1aff20ffff22a2282828ffff3232322a2d2c2e2cffffff3a3aba3d403e3a3b3c393aff403d40ff3ebe444446c6484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d24201d201f1eff20ff2828ff2d2cac2c1f1e201d20ff241e201a1a1a1a0f10121211ff1213161616ffff201fff242423a328282828ff2d2c2e2c282d2c2eff2aaa32ff343636ff3cff403a3b3c363636362d2e2e2c28241f1e201d20ff1e24241f1e201c20219dff282828ffff2d3232322b2d2e2e2c28282828241f201e12110e101212138f161616ff1a1a1a1aff20ff241e201c201fff22ff22ff2d2e2e2cff2babffff393a3a3b3c393aff38b840ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2c2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2c2eff32ff30b0343636ff3cff3c403a3b3c393aff40ff3f4444ff43c349484a4a48494444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db9403ebe44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff1213ffff201f1eff2423a328282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e2424201c201f1e219d24ff28ff2d2c2e2e2cacff3436363638b83c3a3bff39b9403c363636322e2e2c2b2d2e2e2c282828282224201e16161612101212110e138fff1a1a1a1aff201fff24201c201f1effff22ff2dff2bab2c28281f1e201c20219d241e201d201fff1e2424ff2828ff2d2e2eff2d3232ff36ff3a3a3bff40ff444448c842c24a4a48494444403c403c393a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff13161616ff1a1a1aff201f1eff2424201d201f1eff24201a101212110fff1013161616ff1a1a1aff201f1eff2424201d201f1eff24ff23a328ff2d2c2e2cffff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff2424ff282828ff2d2c2e2cac2d2c2e2c28282824241e201d201fff2420161612110f1012ff121316ff1a1a1a1aff201f1eff23a328ffff323230ff343638b83c3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c36363624201f1e201dff1e2424201f1e201cffff28282828ff2d2e2e2cff2d3232322c282824201f201e161616121212110e10138fff1a1a1a1affff241f1e201c20ff22ff222828ff2d2e2effff36ff393a3a3b3c39ff38b8403a3c3b3c322e2c2a2d2cff2828281212110e1012138f161616ff1a1a1a1aff201f201eff24201f1e201cff22241212110e1012ff161616ff1a1a1a1aff201f201eff24201f1e201cff2224ff22a228ff2d2e2e2cff3232ff36363636ff3aba3d403e3a3a3b3c39ff403dff3ebe46c6484a4a494ec746c647c74a49c746c647c7484bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand151 : SeedCover 356250000000 357291666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1786
      0x484a48493c40383a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff13ffffff24241d201f1e20ff24201f1e201a1a1a1a1616161213ffffffff23a3282828ff2d2c2e2c262fab2aaa2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a110f101212ff13161616ffff201f1e20ff2424201d201f1eff241a1a1a1a1213161616ffff201f1e20ff24ff23a32828ff2d2c2e2c282dff2aaa3232302d2c2e2e282828281d201f1e20ff1c24241c201f1e20219d24ffff2cacff343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c36363232322b2d2e2e2c281f201e1a1a1a1a1612131616ffff20ff241e201c201fff22241f201e1a1a1a1a161212110e1012ff1616ffff20ff241e201c201fff2224ff22a2282828ff2d2e2e2cff2bab2e2e2c28282824241f1e201c20219d241e201d201fff20ff28ff2dff2dff3636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201c20ff22241f201e1a1a1a1616161213ff1aff20ff241f1e201c20ff22241f201e1a1a1a161616120e10121211ffff1aff20ffff22a2282828ffff2bab2c3232322a2d2c2e2cffffff3a3aba3d403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c383cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cffffff3aff40ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d24201d201f1eff20ff2828ff2dff2c1f1e201d20ff241e201a1a1a1a1213161616ffff201fff242423a328282828ff2d2c2e2c2a2d2c2eff2aaa32ff343636ff3cff403a3b3c363636362d2e2e2c28241f1e201d20ff2024241f1e201c20219dff282828ffff2d3232322b2d2e2e2c28282828241f201e1213161616ff1a1a1a1aff20ff241e201c201fff22241f201e12110e101212ff161616ff1a1a1a1aff20ff241e201c201fff22ff22a2ff2d2e2e2cff2babffff3a3a3b3c363aff38b840ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2c2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3c403a3b3c383aff40ff3f4444ff43c349484a4a48494444403c383c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db9403ebe44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff13ffff201f1eff24241e201d201fff24201a1a1a1a1616161213ffff201f1eff24ff23a328282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e2424201c201f1e219d24ff28ff2d2c2e2e2cacff34363636ff3c3a3bff39b9403c363636322e2e2c2b2d2e2e2c282828282224201e1616161213ff1a1a1a1aff201fff24201c201f1effff22ff2dff2bab2c28281f1e201c20219d241e201d201fff1e2424ff2828ff2d2e2eff3232ff36ff3a3a3bff40ff444448c842c24a4a48494444403c2d2c2e2c28ff323230282828202424201c201f1eff24ff28ff2d2c2e2effff34363636ff3c3a3bff403c363a3a3bff40ff4444ff4a4a48494444403c403c383a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff13161616ff1a1a1aff201f1eff2424201d201f1eff24201a1213161616ff1a1a1aff201f1eff2424201d201f1eff24ff23a328ff2d2c2e2c262d2c2e2c2fab2aaaff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff1c2424ff282828ff2d2c2e2cac2d2c2e2c28282824241e201d201fff2420161612110f1012ff1316ff1a1a1a1aff201f1eff24241e201d201fff24201616121316ff1a1a1a1aff201f1effff23a328ff2d2c2e2c28ff2aaa323230ff3436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c36363624201f1e201dff202424201f1e201c219dff28282828ff2d2e2e2cff2d3232322c2b2d2e2e2c282824201f201e1616161213ff1a1a1a1affff241f1e201c20ff2224201f201e161616121212110e10ffff1a1a1a1affff241f1e201c20ff22ff22a22828ff2d2e2eff2babff36ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2cff2b2d2e2e2c2828281213161616ff1a1a1a1aff201f201eff24201f1e201cff22241212110e1012ff161616ff1a1a1a1aff201f201eff24201f1e201cff2224ff22a228ff2d2e2e2cff2bab2c3232ff36363636ff3aba3d403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand152 : SeedCover 357291666666 358333333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=13)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1812
      0x484a48493c40383a3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a16161612110f1012ff1013ffffff24241d201f1e20ff24201f1e201a1a1a1a1616161213ffffffff23a3282828ff2d2c2e2c282fab2aaa2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a110f101212ff1013161616ffff201f1e20ff2424201d201f1eff241a1a1a1a1213161616ffff201f1e20ff24ff23a32828ff2d2c2e2c282dff2aaa3232302d2c2e2e282828281d201f1e20ff1e24241c201f1e20219d24ffffffff343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a484947484a4a4942443e3a3b3c36363232322b2d2e2e2c281f201e1a1a1a1a1612131616ffff20ff241e201c201fff22241f201e1a1a1a1a161212110e1012138f1616ffff20ff241e201c201fff2224ff22a2282828ff2d2e2e2cff2bab2e2e2c28282824241f1e201c20219d241e201d201fff20ff28ff2dffff3636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201c20ff22241f201e1a1a1a1616161213ff1aff20ff241f1e201c20ff22241f201e1a1a1a161616120e10121211138fff1aff20ffff22a2282828ffff2bab2c3232322a2d2e2e2cffffff3a3aba3d403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cffffff3aff40ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d24201d201f1eff20ff2828ff2dff2c1f1e201d20ff241e201a1a1a1a1213161616ffff201fff242423a328282828ff2d2c2e2c2a2d2c2eff2aaa32ff343636ff3cff403a3b3c363636362d2e2e2c28241f1e201d20ff2024241f1e201c20219dff282828ffff3232322b2d2e2e2c28282828241f201e1213161616ff1a1a1a1aff20ff241e201c201fff22241f201e12110e101212138f161616ff1a1a1a1aff20ff241e201c201fff22ff22a2ff2d2e2e2cff2babffff3a3a3b3c363aff38b840ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2c2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3c403a3b3c383aff40403c403a3b3c383cff40ff3fbf4444ff43c349484a4a484944443e3c383a3a3bff403d40403c383c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff3ebe44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161212110f10ff1013ffff201f1eff24241e201d201fff24201a1a1a1a1616161213ffff201f1eff24ff23a328282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e2424201c201f1e219d24ff28ff2d2c2e2effff34363636ff3c3a3bff39b9403c363636322e2e2c2b2d2e2e2c282828282224201e1616161213ff1a1a1a1aff201fff24201c201f1effff22ff2dff2bab2c28281f1e201c20219d241e201d201fff1e2424ff2828ff2d2e2eff3232ff36ff3a3a3bff40ff444448c842c24a4a48494444403c2d2c2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff34363636ff3c3a3bff403c363a3a3bff40ff4444ff4a4a48494444403c403c383a3a3bff40403c2d2e2e2c2bff323232282828201a101212110fff1013161616ff1a1a1aff201f1eff2424201d201f1eff24201a1213161616ff1a1a1aff201f1eff2424201d201f1eff24ff23a328ff2d2c2e2c282d2c2e2c2fab2aaaff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff1e2424ff282828ff2d2c2eff2d2c2e2c28282824241e201d201fff2420161612110f1012ff101316ff1a1a1a1aff201f1eff24241e201d201fff24201616121316ff1a1a1a1aff201f1effff23a328ff2d2c2e2c28ff2aaa323230ff3436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a484944444244403e3a3a3b3c36363624201f1e201dff202424201f1e201c219dff28282828ff2d2e2e2cff3232322c2b2d2e2e2c282824201f201e1616161213ff1a1a1a1affff241f1e201c20ff2224201f201e161616121212110e10138fff1a1a1a1affff241f1e201c20ff22ff22a22828ff2d2e2eff2babff36ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2eff2b2d2e2e2c2828281213161616ff1a1a1a1aff201f201eff24201f1e201cff22241212110e1012138f161616ff1a1a1a1aff201f201eff24201f1e201cff2224ff22a228ff2d2e2e2cff2bab2c3232ff36363636ff3aba3d403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand153 : SeedCover 358333333333 359375000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1722
      0x484a48493c40383c3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a1616161013ffffff24241d201f1e20ff24201f1e201a1a1a1a1616161213ffffffff23a3282828ff2d2c2e2c282fab2aaa2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a1013161616ffff201f1e20ff2424201d201f1eff241a1a1a1a1213161616ffff201f1e20ff24ff23a32828ff2d2c2e2c282dff2aaa3232302d2c2e2e282828281d201f1e20ff2024241c201f1e20219d24ffffffff343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a4a4947484a4a4942443e3a3b3c36363232322b2d2e2e2c281f201e1a1a1a1a1612131616ffff20ff241e201c201fff22241f201e1a1a1a1a1612131616ffff20ff241e201c201fff2424ff22a2282828ff2d2e2e2cff2bab2e2e2c28282824241f1e201c20219d241e201d201fff20ff28ff2dffff3636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201c20ff22241f201e1a1a1a1616161213ff1aff20ff241f1e201c20ff24241f201e1a1a1a1616161213ff1aff20ffff22a2282828ffff2bab2e3232322a2d2e2e2cffffff3a3aba3d403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cffffff3aff40ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d24201d201f1eff20ff2828ff2dff2c1f1e201d20ff241e201a1a1a1a1213161616ffff201fff242423a328282828ff2d2c2e2c2a2d2c2eff2aaa32ff30343636ff3cff403a3b3c363636362d2e2e2c28241f1e201d20ff2024241f1e201c20219dff282828ffff3232322b2d2e2e2c28282828241f201e1213161616ff1a1a1a1aff20ff241e201c201fff22241f201e1213161616ff1a1a1a1aff20ff241e201c201fff24ff22a2ff2d2e2e2cff2babffff3a3a3b3c383aff38b840ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff3230b0363636ff3cff3c403a3b3c383cff40403c403a3b3c383cff40ff3fbf4444ff43c342443e3c383a3a3bff403d40ff444448c84a4a484444403c403a3b3c383cff40ff4444ff4944443e3c383a3a3bff403d40403c383c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff3136ff3a3a3b3db940ff3ebe44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161013ffff201f1eff24241e201d201fff24201a1a1a1a1616161213ffff201f1eff24ff23a328282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e2424201c201f1e219d24ff28ff2d2c2e2effff34363636ff3c3a3bff39b9403c363636322e2e2c2b2d2e2e2c282828282224201e1616161213ff1a1a1a1aff201fff24201c201f1effff22ff2dff2bab2c28281f1e201c20219d241e201d201fff1e2424ff2828ff2d2e2eff323231b136ff3a3a3bff40ff4444ff42c24a4a48494444403c2d2c2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff34363636ff3c3a3bff403c363a3a3bff40ff4444ff4a4a48494444403c403c383c3a3bff40403c2d2e2e2c2bff323232282828201a1013161616ff1a1a1aff201f1eff2424201d201f1eff24201a1213161616ff1a1a1aff201f1eff2424201d201f1eff24ff23a328ff2d2c2e2c282d2c2e2c2fab2aaaff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff202424ff282828ff2d2c2eff2d2c2e2c28282824241e201d201fff24201616101316ff1a1a1a1aff201f1eff24241e201d201fff24201616121316ff1a1a1a1aff201f1effff23a328ff2d2c2e2c28ff2aaa323230ff3436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a4a4944444244403e3a3a3b3c36363624201f1e201dff202424201f1e201c219dff28282828ff2d2e2e2cff3232322c2b2d2e2e2c282824201f201e1616161213ff1a1a1a1affff241f1e201c20ff2224201f201e1616161213ff1a1a1a1affff241f1e201c20ff24ff22a22828ff2d2e2eff2babff36ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2eff2b2d2e2e2c2828281213161616ff1a1a1a1aff201f201eff24201f1e201cff22241213161616ff1a1a1a1aff201f201eff24201f1e201cff2424ff22a228ff2d2e2e2cff2bab2e3232ff36363636ff3aba3d403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand154 : SeedCover 359375000000 360416666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1420
      0x484a48493c40383c3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a1616161213ffffffff23282828ff2d2c2e2c282fab2aaa2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a1213161616ffff201f1e20ff24ff232828ff2d2c2e2c282dff2aaa3232302d2c2e2e282828281d201f1e20ff2024241c201f1e20219d24ffffffff343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a4a4947484a4a4942443e3a3b3c36363232322b2d2e2e2c281f201e1a1a1a1a1612131616ffff20ff241e201c201fff242422a2282828ff2d2e2e2cff2bab2e2e2c28282824241f1e201c20219d241e201d201fff20ff28ff2dffff3636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201c20ff24241f201e1a1a1a1616161213ff1aff20ff22a2282828ffff2bab2e3232322a2d2e2e2cffffff3a3aba3d403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff31b1ff3aff40ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d24201d201f1eff20ff2828ff2dff2c2328282828ff2d2c2e2c2a2d2e2eff2aaa32ff30343636ff3cff403a3b3c363636362d2e2e2c28242024241f1e201c20219dff282828ffff3232322b2d2e2e2c28282828241f201e1213161616ff1a1a1a1aff20ff241e201c201fff2422a2ff2d2e2e2cff2babffff3a3a3b3c383aff38b840ff44444444403a3b3c3632302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff363636ff3cff3c403a3b3c383cff40ff3f4444ff43c342443e3c383a3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff3d40ff3e444448c84a4a484444403a3b3c3632322f2c2b2d2e2eff32ff363636ff3c3cbc403a3b3c383cff403fbf4444ff494444403c383c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232ff36ff3a3a3b3db9403ebe44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161213ffff201f1eff24ff2328282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e24242124ff28ff2d2c2e2effff34363636ff3c3a3bff39b9403c363636322e2e2c2b2d2e2e2c2828282822ff2dff2bab2c28281f1e201c20219d241e201d201fff1e2424ff2828ff2d2e2eff323231b136ff3a3a3bff40ff4444ff42c24a4a48494444403c2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff3034363636ff3c3a3bff403c383a3a3bff40ff4444ff4a4a48494444403c403c383c3a3bff40403c2d2e2e2c2bff323232282828201a1213161616ff1a1a1aff201f1eff2424201d201f1eff24ff2328ff2d2c2e2c282d2c2e2c2fab2aaaff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff202424ff282828ff2d2c2eff2d2c2e2c28282824241e201d201fff24201616121316ff1a1a1a1aff201f1effff2328ff2d2c2e2c28ff2aaa323230ff3436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a4a4944444244403e3a3a3b3c36363624201f1e201dff202424201f1e201c219dff28282828ff2d2e2e2cff3232322c2b2d2e2e2c282824201f201e1616161213ff1a1a1a1affff241f1e201c20ff2422a22828ff2d2e2eff2babff36ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2eff2b2d2e2e2c2828281213161616ff1a1a1a1aff201f201eff24201f1e201cff242422a228ff2d2e2e2cff2bab2e3232ff36363636ff3aba3d403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand155 : SeedCover 360416666666 361458333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=12)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1376
      0x484a48493c40383c3a3b3cff40403636363632322d2c2e2c2824241d201f1e20ff24201f1e201a1a1a1a1616161213ffffffff282828ff2d2c2e2c2a2fab2aaa2e2c2b2d2eff32ffff3c3a3b3c3cbc3b40393c3a3b3c362c2e2c282824201d201f1eff241a1a1a1a1213161616ffff201f1e20ff24ff2828ff2d2c2e2c2a2dff2aaa3232302d2c2e2e282828281d201f1e20ff2024241c201f1e20219d24ffffffff343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a4a4947484a4a4942443e3a3b3c36363232322b2d2e2e2c281f201e1a1a1a1a1612131616ffff20ff241e201c201fff2424ff282828ff2d2e2e2cff2bab2e2e2c28282824241f1e201c20219d241e201d201fff20ff28ff2dffff3636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201c20ff24241f201e1a1a1a1616161213ff1aff20ffff282828ffff2bab2e3232322a2d2e2e2cffffff3a3aba3d403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff31b1ff3aff40ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d2420ff2828ff2dff2c2a2d2e2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff38403a3b3c363636362d2e2e2c28242024241f1e201c20219dff282828ffff3232322b2d2e2e2c28282828241f201e1213161616ff1a1a1a1aff20ff241e201c201fff24ffff2d2e2e2cff2babffff3a3a3b3c383aff38b840ff44444444403c403a3b3c383cff40ff4444ff43c342443e3c383a3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff3d403e3c383a3a3bff403d40ff3ebe444448c84a4a484444403c403a3b3c383cff40403a3b3c3632322f2c2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3b3c2d2c2e2c241e201d201fff24201a1a1a1a1616161213ffff201f1eff24ff28282828ff2d2c2e2c28ff2aaa323230282828201d201f1eff1e24242124ff28ff2d2c2e2effff34363636ff3c3a3bff39b9403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff1e2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff4444ff42c24a4a48494444403c2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff3034363636ff3c3a3bff403c383a3a3bff40ff4444ff4a4a48494444403c403c383c3a3bff40403c2d2e2e2c2bff323232282828201a1213161616ff1a1a1aff201f1eff2424201d201f1eff24ff28ff2d2c2e2c2a2d2c2e2c2fab2aaaff36363636ff3c3a3b3cbc3b403c393c3a3b3c36362e281e201c201f219d24201d201f1eff202424ff282828ff2d2c2eff2d2c2e2c28282824241e201d201fff24201616121316ff1a1a1a1aff201f1effff28ff2d2c2e2c2aff2aaa323230ff3436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a4a4944444244403e3a3a3b3c36363624201f1e201dff202424201f1e201c219dff28282828ff2d2e2e2cff3232322c2b2d2e2e2c282824201f201e1616161213ff1a1a1a1affff241f1e201c20ff24ff2828ff2d2e2eff2babff36ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2eff2b2d2e2e2c2828281213161616ff1a1a1a1aff201f201eff24201f1e201cff2424ff28ff2d2e2e2cff2bab2e3232ff36363636ff3aba3d403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand156 : SeedCover 361458333333 362500000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1030
      0x484a48493c40383c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff32ffff3c3a3b3cff3b40393c3a3b3c362e2e2c2a2dff3232302d2c2e2e282828282024241c201f1e20219d24ffffffff343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a4a4947484a4a4942443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241e201d201fff20ff28ff2dffff3636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2cffffff3a3aba403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff2d2e2e2c28241f1e201d20ff1e242421ff282828ffff3232322b2d2e2e2cffff31b1ff3a3db940ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d2420ff2828ff2dff2c2a2d2e2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3a403a3b3c363636362d2e2e2c282420242421ff282828ffff3232322b2d2e2e2cffffff3a3a3b3c383aff38b840ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c383a3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff403e3c383a3a3bff403d40ff3ebe444448c84a4a484444403c403a3b3c383cff40403a3b3c3632322f2c2b2d2e2eff32ff363636ff3cff403a3b3c393cff40ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3b3c2d2c2e2c28ff3232302828281e24242124ff28ff2d2c2e2effff34363636ff3c3a3bff39b9403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff1e2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff4444ff42c24a4a48494444403c2d2e2e2c2aff323230282828202424201c201f1e219d24ff28ff2d2c2e2eff2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff30b036363636ff3c3a3bff38403c383a3a3bff40ff4444ff4a4a48494444403c403c383c3a3bff40403c2d2e2e2c2bff3232322a2d2e2e2c2fabff36363636ff3c3a3bff3b403c393c3a3b3c36362e281e201c201f219d24202424ff282828ff2d2c2eff2d2e2e2c2aff323230ff3436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a4a4944444244403e3a3a3b3c36363624201f1e201dff20242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff36ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2eff2b2d2e2e2cff2e3232ff36363636ff3aba403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand157 : SeedCover 362500000000 363541666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 964
      0x484a48493c40383c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2c32ffff3c3a3b3cff3b40393c3a3b3c362e2e2c2a2dff3232302d2c2e2e282828282024241c201f1e20219d24ffffffff30343636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a4a4947484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241e201d201fff20ff28ff2dff31b13636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3a3aba403e3a3b3c383aff403d40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff2d2e2e2c28241f1e201d20ff1e242421ff282828ffff3232322b2d2e2e2cffff31b1ff3a3db940ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d2420ff2828ff2dff2c2a2d2e2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3a403a3b3c383aff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c383a3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff403e3c383a3a3bff403d40ff3ebe444448c84a4a484444403c403a3b3c383cff40403a3b3c3632322f2c2b2d2e2eff32ff363636ff3cff403a3b3c393cff40ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff1e2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff4444ff42c24a4a48494444403c2d2e2e2c2aff323230282828202424201c201f1e219d24ff28ff2d2c2e2eff2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff30b036363636ff3c3a3bff3a403c383a3a3bff40ff4444ff4a4a48494444403c403c383c3a3bff40403c2d2e2e2c2bff2c3232322a2d2e2e2c2fabff36363636ff3c3a3bff3b403c393c3a3b3c36362e281e201c201f219d24202424ff282828ff2d2c2eff2d2e2e2c2aff323230ff303436ff3c3a3bff39b940ff3fbf4444ff47484a484947484a4a4944444444403e3a3a3b3c36363624201f1e201dff20242421ff28282828ff2d2e2e2cff3232322c2b2d2e2eff31b136ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ff3aba403e3a3a3b3c38ff403dff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand158 : SeedCover 363541666666 364583333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1222
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40383c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2c32ffff3c3a3b3cff3b40393c3a3b3c362e2e2c2a2dff3232302d2c2e2e282828282024241c201f1e20219d24ffffff2e2e2c2a2dff3232302d2c2e2e282828282024241c201f1e20ff24ffffffff30b0363636ff3c3a3b3cff39b94040ff3fbf44444444ff47484a4a4947484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241e201d201fffff28ff2dff3232322b2d2e2e2cff2e2e2c282828242421241e201d201fff20ff28ff2dffff31b13636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3a3aba403e3a3b3c383aff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe444446c6484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff2d2e2e2c28241f1e201d20ff20242421ff282828ffff3232322b2d2e2e2cffff31b1ff3a3db940ff4444ff484a4a484444403a3b3c3632302c2e2e282824241e201c201f219d2420ff2828ff2dff2c2a2d2e2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3c403a3b3c383cff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c383a3a3bff403c363636322e2e2c2a2dff2c2b2d2e2eff2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff3d40ff3ebe444448c84a4a484444403a3b3c3632322f2c2b2d2e2eff32ff363636ff3c3cbc403a3b3c383cff40403a3b3c3632322c2e2c282d2fab2c2b2d2e2eff32ff363636ff3cff403a3b3c393cff40ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e201d201fff1e2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff4444ff42c24a4a48494444403c2d2e2e2c2aff323230282828202424201c201f1e219d24ff28ff2d2c2e2eff2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff30b036363636ff3c3a3bff3a403c383a3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c383c3a3bff40403c2d2e2e2c2bff2c3232322a2d2e2e2c2fabff36363636ff3c3a3bff3b403c393c3a3b3c36362e281e201c201f219d24202424ff282828ff2d2c2eff2d2e2e2c2aff3232302e281e201c201fff24202424ff282828ff2d2c2eff2d2e2e2c2aff323230ff30b03636ff3c3a3bff39b940ff3fbf4444ff47484a484947484a4a4944444444403e3a3a3b3c36363624201f1e201dff242421ff28282828ff2d2e2e2cff3232322c2b2d2e2eff24201f1e201dff20242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff31b136ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ff3aba403e3a3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebe46c6484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand159 : SeedCover 364583333333 365625000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1260
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2c32ffff3c3a3b3cff3b40393c3a3b3c362e2e2c2a2dff3232302d2c2e2e282828282024242124ffffff2e2e2c2a2dff3232302d2c2e2e282828282024241c201f1e20ff24ffffffff30b0363636ff3c3a3b3cff39b94040ff3fbf44444444ff484a4a494447484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241e201d201fffff28ff2dff3232322b2d2e2e2cff2e2e2c2828282424212420ff28ff2dffff31b13636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3a3aba403e3a3b3c383aff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff2d2e2e2c282420242421ff282828ffff3232322b2d2e2e2cffff31b1ff3a3a3b3c363a3db938b840ff4444ff484a4a484444403a3b3c3632302c2e2e28282424212420ff2828ff2dff2c2a2d2e2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3c403a3b3c383cff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c362e2e2c2b2dff2c282828282024242124ffff2d2e2eff323232ff363636ff3a3a3b3c383a3a3bff38b8403c363636322e2e2c2a2dff2c2b2d2e2eff2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff3d40ff3ebe444448c84a4a484444403a3b3c3632322f2c2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322e2e2c2a2d2fab2c2b2d2e2eff32ff363636ff3cff403a3b3c393c3a3b3c3636363232302c2e2e2420242421ff28282828ff2dff2c2a2d2e2effff34ff3cff39b940ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff4444ff42c24a4a48494444403c393c3a3b3c2d2e2e2c2aff3232302828282024242124ff28ff2d2c2e2eff2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff30b036363636ff3c3a3bff39b93c403c383c3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2c3232322a2d2e2e2c2fabff36363636ff3c3a3bff3b403c393c3a3b3c36362e282124202424ff282828ff2d2c2eff2d2e2e2c2aff3232302e281e201c201fff24202424ff282828ff2d2c2eff2d2e2e2c2aff323230ff30b03636ff3c3a3bff39b940ff3fbf4444ff484a48494447484a4a4944444444403e3a3a3b3c36363624201f1e201dff242421ff28282828ff2d2e2e2cff3232322c2b2d2e2eff2420242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff31b136ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ff3aba403e3a3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup07 : SeedCover 345833333333 365625000000 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand140 certifiedBand141) (SeedCover.join certifiedBand142 (SeedCover.join certifiedBand143 certifiedBand144))) (SeedCover.join (SeedCover.join certifiedBand145 certifiedBand146) (SeedCover.join certifiedBand147 (SeedCover.join certifiedBand148 certifiedBand149)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand150 certifiedBand151) (SeedCover.join certifiedBand152 (SeedCover.join certifiedBand153 certifiedBand154))) (SeedCover.join (SeedCover.join certifiedBand155 certifiedBand156) (SeedCover.join certifiedBand157 (SeedCover.join certifiedBand158 certifiedBand159)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand160 : SeedCover 365625000000 366666666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=10)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1258
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3c362e2e2c2a2dff3232302d2c2e2e282828282024242124ffffff2e2e2c2a2dff3232302d2c2e2e282828282024241c201f1e20ff24ffffffff30b0363636ff3c3a3b3cff39b94040ff3fbf44444444ff484a4a494447484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241e201d201fffff28ff2dff3232322b2d2e2e2cff2e2e2c2828282424212420ff28ff2dffff31b13636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241f1e201d20ff242421ff282828ffff3232322b2d2e2e2cff2d2e2e2c282420242421ff282828ffff3232322b2d2e2e2cffff31b1ff3a3a3b3c363a3db938b840ff4444ff484a4a484444403a3b3c3632302c2e2e28282424212420ff2828ff2dff2c2a2d2e2eff3232302c2e2e282824241e201c201fff2420ff2828ff2dff2c2a2d2e2eff32ff30b0363636ff3cff3c403a3b3c383cff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c362e2e2c2b2dff2c282828282024242124ffff2d2e2eff323232ff363636ff3a3a3b3c383a3a3bff38b8403c363636322e2e2c2a2d2fab2c2b2d2e2eff2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c2a2dff2e3232ff36ff3a3c3bff3d40ff3ebe444448c84a4a484444403a3b3c3632322f2c2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322e2e2c2a2d2fab2c2b2d2e2eff2c32ff363636ff3cff403a3b3c393c3a3b3c3636363232302c2e2e2420242421ff28282828ff2dff2c2a2d2e2effff34ff3cff39b940ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e201d201fff2424ff2828ff2d2e2eff3232322e2e2c2b2dff2c282821241e2424ff2828ff2d2e2eff3232ff31b136ff3a3a3b3db940ff4444ff42c24a4a48494444403c393c3a3b3c2d2e2e2c2aff3232302828282024242124ff28ff2d2c2e2eff2d2e2e2c2aff323230282828202424201c201f1eff24ff28ff2d2c2e2effff30b036363636ff3c3a3bff39b93c403c383c3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322a2d2e2e2c2fabff36363636ff3c3a3bff403c393c3a3b3c36362e282124202424ff282828ff2d2c2eff2d2e2e2c2aff3232302e281e201c201fff24202424ff282828ff2d2c2eff2d2e2e2c2aff323230ff30b03636ff3c3a3bff39b940ff3fbf4444ff484a48494447484a4a4944444444403e3a3a3b3c36363624201f1e201dff242421ff28282828ff2d2e2e2cff3232322c2b2d2e2eff2420242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff31b136ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand161 : SeedCover 366666666666 367708333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1332
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3c362e2e2c2a2dff3232302d2c2e2e282828282024242124ffffff2e2e2c2a2dff3232322d2c2e2e282828282024242124ffffffff30b0363636ff3c3a3b3cff39b94040ff3fbf44444444ff484a4a494447484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241eff28ff2dff3232322b2d2e2e2cff2e2e2c2828282424212420ff28ff2dffff31b13636ff3a3a3b3c383aff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241e242421ff282828ffff3232322b2d2e2e2cff2d2e2e2c282420242421ff282828ffff3232322b2d2e2e2cffff31b1ff3a3a3b3c363a3db938b840ff4444ff484a4a484444403a3b3c3632322c2e2e28282424212420ff2828ff2dff2c2a2d2e2eff3230b0363636ff3cff3c403a3b3c383cff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c362e2e2c2b2dff2c282828281e24242124ffff2d2e2eff3232322e2e2c2b2dff2c282828282024242124ffff2d2e2eff323232ff31b1363636ff3a3a3b3c383a3a3bff38b8403c363636322e2e2c2a2d2fab2c2b2d2e2eff2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c2a2dff2c28281f201e1a1a1a16101212110fff101212110c0a0c0c0cffff1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae3232ff36ff3a3c3bff3d40ff3ebe444448c84a4a484444403a3b3c3632322c2e2e282824241e201a1a1a1a18ff201fff24201a16160c0c0c0c0cff10121211ff0c12121211ff16ff1a1a1aff201f1effff2828ff2dff2f2c2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322e2e2c2a2d2fab2c2b2d2e2eff2c32ff363636ff3cff403a3b3c393c3a3b3c3636363232302c2e2e2420242421ff28282828ff2dff2c2a2d2e2eff3232302c2e2e2420242421ff28282828ff2dff2c2a2d2e2effff30b036ff3cff39b940ff3fbf4444ff494444403c383c3a3bff403d40ff44444444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e2424ff2828ff2d2e2eff3232ff3136ff3a3a3b3db940ff4444ff42c24a4a48494444403c393c3a3b3c2d2e2e2c2aff3232302828282024242124ff28ff2d2c2e2eff2d2e2e2c2aff3232322828282024242124ff28ff2d2c2e2effff30b036363636ff3c3a3bff39b93c403c383c3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322a2d2e2e2c2fabff36363636ff3c3a3bff403c393c3a3b3c36362e282124202424ff282828ff2d2c2eff2d2e2e2c2aff3232302e282124202424ff282828ff2d2c2eff2d2e2e2c2aff323232ff30b03636ff3c3a3bff39b940ff3fbf4444ff484a48494447484a4a4944444444403e3a3a3b3c363636241e242421ff28282828ff2d2e2e2cff3232322c2b2d2e2eff2420242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff31b136ff3a3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand162 : SeedCover 367708333333 368750000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1136
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3c362e2e2c2a2dff3232322d2c2e2e282828282024242124ffffff30b0363636ff3c3a3b3cff39b94040ff3fbf44444444ff484a4a494447484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c282828242421241eff28ff2dffff313636ff3a3a3b3c383cff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c28241e242421ff282828ffff3232322b2d2e2e2cffff31ff3a3a3b3c363a3db938b840ff4444ff484a4a484444403a3b3c3632322c2e2e28282424212420ff2828ff2dff2c2a2d2e2eff32ff363636ff3cff3c403a3b3c383cff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c362e2e2c2b2dff2c282828281e24242124ffff2d2e2eff323232ff31363636ff3a3a3b3c383c3a3bff38b8403c363636322e2e2c2a2d2fab2c2b2d2e2eff2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c28281f201e1a1a1a16101212110fff101212110c0a0c0c0cffff1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae3232ff36ff3a3c3bff3d40ff3ebe44444845c34a4a484444403a3b3c3632322c2e2e282824241e201a1a1a1a18ff201fff24201a16160c0c0c0c0cff10121211ff0e12121211ff16ff1a1a1aff201f1effff2828ff2dff2f2c2628282828ff2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322e2e2c2a2d2fab2c2b2d2e2eff2e32ff363636ff3cff403a3b3c393c3a3b3c3636363232322c2e2e2420242421ff28282828ff2dff2c2a2d2e2eff30b036ff3cff39b940ff3fbf4444ff44494444403c383c3a3bff403d40ff44444444403c393c3a3bff403c363636322e2e2c2b2dff2c282821241e2424ff2828ff2d2e2eff3232ff36ff3a3a3b3db940ff4444ff42c24a4a48494444403c393c3a3b3c2d2e2e2c2aff3232322828282024242124ff28ff2d2c2e2eff30b036363636ff3c3a3bff39b93c403c383c3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322a2d2e2e2c2fabff36363636ff3c3a3bff403c393c3a3b3c36362e282124202424ff282828ff2d2c2eff2d2e2e2c2aff32323230b03636ff3c3a3bff39b940ff3fbf4444ff484a48494447484a4a4944444444403e3a3a3b3c363636241e242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff3136ff3c3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand163 : SeedCover 368750000000 369791666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 1056
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322d2e2e2c2a2fab2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3c362e2e2c2a2dff3232322d2c2e2e282828282024242124ffffffff363636ff3c3a3b3cff39b94040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c36363232322b2d2e2e2cff2e2e2c2828282424212420ff28ff2dffff3636ff3a3a3b3c383cff38b8403c3b3c363636362d2e2e2c2bff2e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff403a3b3c363636362d2e2e2c282420242421ff282828ffff3232322b2d2e2e2cffffff3a3a3b3c383a3db938b840ff4444ff484a4a484444403c403a3b3c383cff40ff44444444403c403a3b3c383cff40ff4444ff43c344443e3c362e2e2c2b2dff2c282828282024242124ffff2d2e2eff323232ff363636ff3a3a3b3c383c3a3bff38b8403c363636322e2e2c2a2d2fab2c2b2d2e2eff2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c28281f20201a1a1a16101212110fff101212110c0c0c0c0cffff1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae3232ff36ff3a3c3bff3d40ff3ebe44444845c34a4a484444403a3b3c3632322c2e2e282824241e201a1a1a1a18ff201fff24201a16160c0c0c0c0cff10121211ff0e12121211ff16ff1a1a1aff201f1effff2828ff2dff2f2c2628282828ff2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322e2e2c2a2d2fab2c2b2d2e2eff2e32ff363636ff3cff403a3b3c393c3a3b3c3636363232322c2e2e2420242421ff28282828ff2dff2c2a2d2e2effff36ff3cff39b940ff3fbf4444ff44494444403c383c3a3bff403d40ff44444444403c393c3a3bff403d40ff4444ff42c24a4a48494444403c393c3a3b3c2d2e2e2c2aff3232322828282024242124ff28ff2d2c2e2effff36363636ff3c3a3bff39b93c403c383c3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322a2d2e2e2c2fabff36363636ff3c3a3bff403c393c3a3b3c36362e282124202424ff282828ff2d2c2eff2d2e2e2c2aff323232ff3636ff3c3a3bff39b940ff3fbf4444ff484a48494647484a4a4944444444403e3a3a3b3c3636362420242421ff28282828ff2d2e2e2cff3232322c2b2d2e2effff36ff3c3a3b3c38ff38b8403a3c3b3c322e2c2a2d2e2fab2b2d2e2e2cff2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand164 : SeedCover 369791666666 370833333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 720
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322f2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff403a3b3c383c3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff43424444444444443e3c383c3a3bff403c363636322e2e2c2a2d2fab2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c28281f20201a1a1a160c0c0a0c0c10901212110fff101212110c0c0c0c0cff138f1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae3232ff36ff3a3c3bff3d40ff3ebe444448c845c3424a4a484444403a3b3c3632322c2e2e282824241e201a1a1a1a1aff201fff24201a16160c0c0c0c0cff10121211ff100e1212120c0c0c0c0cff11ff16ff1a1a1aff201f1effff2828ff2dff2f2c2628282828ff2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322f2c2b2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff3fbf4444444440444443c344c4494444403c393c3a3bff403d40ff444442c24a4a48494444403c393c3a3bff3c403c383c3a3bff40ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3fbf4444ff484a48494647484a4a4944444444403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2e2fab2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand165 : SeedCover 370833333333 371875000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 752
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322f2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff3a403a3b3c383c3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff424444444444443e3c383c3a3bff403c363636322e2e2c2a2d2fab2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c28281f20201a1a1a160c0c0a0c0c10901212110fff101212110c0c0c0c0cff138f1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae3232ff36ff3a3c3bff3d40ff3ebe44444444403c383c3a3bff403d40ff444448c845c342c24a4a484444403c403a3b3c383cff40ff44444444403a3b3c3632322c2e2e282824241e201a1a1a1a1aff201fff24201a16160c0c0c0c0cff10121211ff100e1212120c0c0c0c0cff11ff16ff1a1a1aff201f1effff2828ff2dff2f2c2628282828ff2b2d2e2eff32ff363636ff3c3cbc403a3b3c393cff40403a3b3c3632322f2c2b2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff3fbf44444444404444ff43c344c4494444403c393c3a3bff403d40ff4444ff4a4a48494444403c393c3a3bff3c403c383c3a3b3db940ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3fbf4444ff484a48494647484a4a4944444444403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2e2fab2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand166 : SeedCover 371875000000 372916666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 752
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322f2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff3a403a3b3c383c3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff424444444444443e3c383c3a3bff403c363636322e2e2c2a2d2fab2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c28281f20201a1a1a160c0c0a0c0c10901212110fff101212110c0c0c0c0cff138f1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2e2bab3232ff36ff3a3c3bff40ff3ebe44444444403c393c3a3bff403d40ff444448c845c342c24a4a484444403c403a3b3c383cff40ff44444444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201a16160c0c0c0c0cff10121211ff120e1212120c0c0c0c0cff11ff16ff1a1a1aff201f1effff2828ff2dff2a2f2c2628282828ff2b2d2e2eff32ff363636ff3cff403a3b3c393cff40403a3b3c3632322f2c2b2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff3fbf44444444424444ff43c344c4494444403c393c3a3bff403d40ff4444ff4a4a48494444403c393c3a3bff3c403c383c3a3b3db940ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3fbf4444ff484a48494647484a4a4944444444403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2e2fab2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand167 : SeedCover 372916666666 373958333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 988
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322f2e2c2b2d2eff2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2c2fabffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c393cff3c403c3b3c363636362d2e2e2c28241f1e201a1a1a1a18ff20ff24241f20201a20ffff282828ffff3232322826282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff424444444444443e3c383c3a3bff403c363636322e2e2c2a2d2fab2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c2b2d2e2e2c28281f20201a1a1a160c0c0a0c0c10901212110fff101212110c0c0c0c0cff138f1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae2bab3232ff36ff3a3c3bff40ff3ebe44444444403c393c3a3bff403c363636322e2e2c2826282828ff2dff2c28281f20201a20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2eff3232ff36ff3a3c3bff3d40ff444448c845c342c24a4a484444403a3b3c3632322c2e2e282824241e201a1a1a1a18ff201fff24201d201f1effff2828ff2dff2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c383cff40ff44444444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201a16160c0c0c0c0cff10121211ff120e1212120c0c0c0c0cff11ff16ff1a1a1aff201f1effff2828ff2d2e2e2e282dff2aaa2f2c2628282828ff2b2d2e2eff32ff363636ff3cff403a3b3c393cff40403a3b3c3632322f2c2b2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff3fbf44444444424444ff43c344c4494444403c393c3a3bff403d40ff4444ff4a4a48494444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1eff2424201a1a1a1a18ff201f1eff24ff28ff2d2c2e2effff36363636ff3c3a3bff3cbc403c383c3a3b3db940ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2d2e2e2c2bff2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3fbf4444ff484a48494647484a4a4944444444403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2e2fab2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand168 : SeedCover 373958333333 375000000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 966
      0x484a48493636363632322f2e2c2b2d2eff32ffff3c3a3b3cff40393c3a3b3cff40403636363632322f2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c383cff403c3b3c363636362e3232322fffff3aff403e3a3b3c383cff403c3b3c363636362e3232322a2d2e2e2cffffff3aff40ff3ebe4444ff484a4a494444403a3b3c38393cff3c403c3b3c363636362d2e2e2c28241f1e201a1a1a1a18ff20ff24241f20201a20ffff282828ffff3232322826282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff424444444444443e3c383c3a3bff403c363636322f2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2dff2c2b2d2e2e2c28281a1a1a1a1aff1f20201a1a1a160c0c0a0c0cff1212110fff101212110c0c0c0c0cff138f1616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae2bab3232ff36ff3a3c3bff40ff3ebe44444444403c38393c3a3bff403c363636322e2e2c2826282828ff2dff2c28281f20201a20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2eff3232ff36ff3a3c3bff3d40ff444448c845c342c24a4a484444403a3b3c3632322c2e2e282824241e201a1a1a1a18ff201fff24201d201f1effff2828ff2dff2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c38393cff40ff44444444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201a16160c0c0c0c0cff10121211ff120e1212120c0c0c0c0cffff16ff1a1a1aff201f1a1a1a1a181e9effff2828ff2d2e2e2e282dff2aaa2f2c2628282828ff2b2d2e2eff32ff363636ff3cff403a3b3c393cff40403a3b3c3632322f2e32ff363636ff3cff403a3b3c393cff40ff3fbf44444444424444ff43c344c4494444403c393c3a3bff403d40ff4444ff4a4a48494444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1eff2424201a1a1a1a18ff201f1eff24ff28ff2d2c2e2effff36363636ff3c3a3bff3cbc403c38393c3a3b3db940ff4444ff4a4a48494444403c2d2e2e2c2bff3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3fbf4444ff484a48494647484a4a4944444444403e3c3a3b3c38ff403a3c3b3c322f2e3232ff36363636ffff403e3c3a3b3c38ff403a3c3b3c322e2c2a2d2eff2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand169 : SeedCover 375000000000 376041666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 974
      0x484a48493636363632322f2e2c2b2d2eff2c32ffff3c3a3b3cff40393c3a3b3cff40403636363632322f2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3fbf44444444ff484a4a494647484a4a4944443e3a3b3c383cff403c3b3c363636362e3232322fffff3aff40403a3b3c383cff403c3b3c363636362e3232322a2d2e2e2c2fabffff3aff40ff3ebe4444ff484a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c28241f1e201a1a1a1a1aff20ff24241f20201a20ffff282828ffff3232322826282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff424444444444443e3c383c3a3bff403c363636322f2e3232ff36ff3a3c3bff40403c383c3a3bff403c363636322e2e2c28262828282aaa2d2fab2c2b2d2e2e2c28281a1a1a1a1aff1f20201a1a1a160c0c0a0c0cff1212110fff131616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae2bab3232ff36ff3a3c3bff40ff3ebe44444444403c363436363638b8393c3a3bff403c363636322e2e2c2826282828ff2dff2c28281f20201a20ff241e201a1a1a1a1aff201fff2424ff2828ff2d2e2eff3232ff36ff3a3c3bff3d40ff444448c845c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201d201f1effff2828ff2dff2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c363636363438b8393cff40ff44444444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201a1616120e1212120c0c0c0c0cffff16ff1a1a1aff201f1a1a1a1a181e9effff2828ff2d2e2e2e282dff2aaa2f2c2628282828ff2b2d2e2eff2c32ff363636ff3cff403a3b3c393cff40403a3b3c3632322f2e32ff363636ff3cff403a3b3c393cff40ff3fbf44444444424444ff43c344c4494444403c393c3a3bff403d40ff4444ff4a4a48494444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1eff2424201a1a1a1a1aff201f1eff24ff28ff2d2c2e2effff36363636ff3c3a3bff3cbc403c363636343638b8393c3a3b3db940ff4444ff4a4a48494444403c2d2e2e2c2bff2c3232322fff36363636ff3c3a3bff403c393c3a3bff40403c2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3fbf4444ff484a48494647484a4a4944444444403e3c3a3b3c38ff403a3c3b3c322f2e3232ff36363636ffff40403c3a3b3c38ff403a3c3b3c322e2c2a2d2e2fab2e3232ff36363636ffffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand170 : SeedCover 376041666666 377083333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 790
      0x484a48493636363632322f2c32ffff3c3a3b3cff40393c3a3b3cff4040ff3f44444444ff484a4a494647484a4a494444403a3b3c383cff403c3b3c363636362e3232322fffff3aff403ebe4444ff484a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c28241f1e201a1a1a1a1aff20ff24241f20201c20ffff282828ffff3232322826282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff484a4a484444403c403a3b3c383cff40ff4444ff42444444444444403c383c3a3bff403c363636322e2e2c28262828282aaa2d2fab2c2b2d2e2e2c28281a1a1a1a1aff20201a1a1a160c0c0a0c0cff1212110fff131616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae2bab3232ff36ff3a3c3bff403ebe44444444403c363436363638b8393c3a3bff403c363636322e2e2c2826282828ff2dff2c28281f20201c20ff241e201a1a1a1a1aff201fff2424ff2828ff2d2e2eff3232ff36ff3a3c3bff3d40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201d201f1effff2828ff2dff2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c363636363438b8393cff40ff44444444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201a1616120e1212120c0c0c0c0cffff16ff1a1a1aff201f1a1a1a1a18ffffff2828ff2d2e2e2e2a2dff2aaa2f2c2828282828ff2b2d2e2eff2c32ff363636ff3cff403a3b3c393cff40ff3f44444444424444ff43c344c44444403c393c3a3bff403d40ff4444ff4a4a48494444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1eff2424201a1a1a1a1aff201f1eff24ff28ff2d2e2e2effff36363636ff3c3a3bff3cbc403c363636343638b8393c3a3b3db940ff4444ff4a4a48494444403c2c3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3f4444ff484a48494647484a4a494444444440403c3a3b3c38ff403a3c3b3c322f2e3232ff36363636ffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand171 : SeedCover 377083333333 378125000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=14)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 826
      0x484a4a493636363632322f2e32ffff3c3a3b3cff40393c3a3b3cff4040ff3f44444444ff484a4a494647484a4a494444403a3b3c383cff403c3b3c363636362e3232322fffff3aff403ebe4444ff484a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c28241f1e201a1a1a1a1aff20ff24241a1a1a1a1aff1f20201c20ffff282828ffff3232322826282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff424444444448c84a4a484444403c403a3b3c383cff40ff4444ff42444444444444403c383c3a3bff403c363636322e2e2c28262828282aaa2d2fab2c2b2d2e2e2c28281a1a1a1a1aff20201a1a1a160c0c0a0c0cff1212110fff131616ff1aff20ff241e201a1a1a1a18ff201fff2424ff2828ff2d2e2e2eae2bab3232ff36ff3a3c3bff403ebe44444444403c363436363638b8393c3a3bff403c363636322e2e2c2826282828ff2dff2c28281a1a1a1a1aff1f20201c20ff241e201a1a1a1a1aff201fff2424ff2828ff2d2e2eff3232ff36ff3a3c3bff3d40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201d201f1a1a1a1a181e9effff2828ff2dff2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c363636363438b8393cff40ff44444444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201a1616120e1212120c0c0c0c0cffff16ff1a1a1aff201f1a1a1a1a18ffffff2828ff2d2e2e2e2a2dff2aaa2f2c2828282828ff2b2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff3f44444444424444ff43c344c44444403c393c3a3bff403d40ff4444ff4a4a484444424444ff494444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1a1a1a1a181e9eff2424201a1a1a1a1aff201f1eff24ff28ff2d2e2e2effff36363636ff3c3a3bff3cbc403c363636343638b8393c3a3b3db940ff4444ff4a4a48494444403c2e3232322fff36363636ff3c3a3bff403c393c3a3bff40ff3f4444ff484a4a494647484a4a494444444440403c3a3b3c38ff403a3c3b3c322f2e3232ff36363636ffff3ebeff484a4a494ec746c647c74aca49c746c647c748c84bc746c647c74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand172 : SeedCover 378125000000 379166666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 516
      0x484a4a494647484a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c28241f1e201a1a1a1a1aff20ff24241a1a1a1a1aff1f20201c20ffff282828ffff3232322828282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff42444444444444403c383c3a3bff403c363636322e2e2c28262828282aaa2d2fab2c2b2d2e2e2eae3232ff36ff3a3c3bff40ff44444444403c363436363638b8393c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e2c28281a1a1a1a1aff1f20201c20ff241e201a1a1a1a1aff201fff2424ff2828ff2d2e2eff2bab3232ff36ff3a3c3bff3d40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201fff24201d201f1a1a1a1a181e9effff2828ff2d2e2e2e262dff2aaa2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c363636363438b8393cff40ff44444444403a3b3c3632322e2e2e2a2dff2f2c2828282828ff2b2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1a1a1a1a181e9eff2424201a1a1a1a1aff201f1eff24ff28ff2d2e2e2effff36363636ff3c3a3bff3cbc403c363636343638b8393c3a3b3db940ff4444ff4a4a48494647484a4a494ec74aca49c748c84bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand173 : SeedCover 379166666666 380208333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 544
      0x484a4a494647424444444448c84a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201a1a1a1a1aff20ff1e24241a1a1a1a1aff1f20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2cffffff3a3a3b3c383cff3db940ff4444ff42444444444444403c383c3a3bff403c363636322e2e2c2826282828ff2d2fab2c2b2d2e2e2eae3232ff36ff3a3c3bff40ff44444444403c363436363638b8393c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e2c28281a1a1a1a1aff1f20201c20ff241e201a1a1a1a1aff201fff1e2424ff2828ff2d2e2eff2bab3232ff36ff3a3c3bff3d40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201f219d24201d201f1a1a1a1a181e9effff2828ff2d2e2e2e282dff2aaa2c2628282828ff2d2e2eff32ff363636ff3c3cbc403a3b3c363636363438b8393cff40ff44444444403a3b3c3632322e2e2e2a2dff2f2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1a1a1a1a181e9eff2424201a1a1a1a1aff201f1e219d24ff28ff2d2e2e2e282d2e2e2eff2aaaff36363636ff3c3a3bff3cbc403c363636343638b8393c3a3b3db940ff4444ff4a4a484444424444ff494647484a4a494ec74aca49c748c84bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand174 : SeedCover 380208333333 381250000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 596
      0x484a4a494647424444444448c84a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201a1a1a1a1aff20ff1e24241a1a1a1a1aff1f20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2cffffff3c3a3b3c383cff3db940ff4444ff4244444444ff4a4a494444403c403a3b3c383cff40ff4444ff44444444444444403c383c3a3bff403c363636322e2e2c2826282828ff2d2fab2c2b2d2e2e2eae3232ff36ff3a3c3bff40ff44444444403c363436363638b8393c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e2c28281a1a1a1a1aff1f20201c20ff241e201a1a1a1a1aff201fff1e2424ff2828ff2d2e2eff2bab3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201f219d24201d201f1a1a1a1a181e9effff2828ff2d2e2e2e282dff2aaa2c2628282828ff2d2e2eff32ff363636ff3cff403a3b3c363636363438b8393cff40ff44444444403a3b3c3632322e2e2e2a2dff2f2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c393c3a3bff403d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1a1a1a1a181e9eff2424201a1a1a1a1aff201f1e219d24ff28ff2d2e2e2e282d2e2e2eff2aaaff36363636ff3c3a3bff3cbc403c363636343638b8393c3a3b3db940ff4444ff4a4a484444424444ff494647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand175 : SeedCover 381250000000 382291666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 606
      0x484a4a494647424444444448c84a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c2b2d2e2e2c28241f1e201a1a1a1a1aff20ff2024241a1a1a1a1aff1f20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2cffffff3c3c3b3c343c3a3b3c383cff38b83db940ff4444ff4244444444ff4a4a494444403c403a3b3c383cff40ff4444ff44444444444444403c383c3a3bff403c363636322e2e2c2826282828ff2d2fab2c2b2d2e2eff3232ff36ff3a3c3bff40ff44444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e2c28281a1a1a1a1aff1f20201c20ff241e201a1a1a1a1aff201fff1e2424ff2828ff2d2e2eff2bab3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201f219d24201d201f1a1a1a1a181e9effff2828ff2d2e2e2e282dff2aaa2c2828282828ff2d2e2eff32ff363636ff3cff403a3b3c3636363634ff393cff40ff44444444403a3b3c3632322e2e2e2a2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c393c3a3bff403d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c393c3a3b3c2d2e2e2c2628282828ffff323232282828201d201f1a1a1a1a181e9eff2424201a1a1a1a1aff201f1e219d24ff28ff2d2e2e2e282d2e2e2eff2aaaff36363636ff3c3a3bff3cbc39b9403c363636343638b8393c3a3b3db940ff4444ff4a4a484444424444ff494647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand176 : SeedCover 382291666666 383333333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 640
      0x484a4a49424444444446c647424444444448c84a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c2b2d2e2e28282628282cac28241f1e201a1a1a1a1aff20ff2024241a1a1a1a1aff1f20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2cffffff3c3c3b3c363c3a3b3c383cff38b83db940ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c383cff40ff4444ff44444444444444403c383c3a3bff403c363636322e2e2c2826282828ff2d2fab2c2b2d2e2eff3232ff36ff3a3c3bff40ff44444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e2c28281a1a1a1a1aff20201c20ff241e201a1a1a1a1aff201fff1e2424ff2828ff2d2e2eff2bab3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201f219d24201d201f1a1a1a1a18ffffff2828ff2d2e2e2e2a2dff2aaa2c2828282828ff2d2e2eff32ff363636ff3cff403a3b3c3636363634ff393cff40ff44444444403a3b3c3632322e2e2e2a2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c393c3a3bff403c363c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c393c3a3b3c2d2e2e2c2828282828ffff323232282828201d201f1a1a1a1a181e9eff2424201a1a1a1a1aff201f1e219d24ff28ff2828282828ff2d2e2e2e2a2d2e2e2eff2aaaff36363636ff3c3a3bff3cbc39b9403c363636343638b8393c3a3b3db940ff4444ff4a4a484444424444ff49444442444446c647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand177 : SeedCover 383333333333 384375000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 650
      0x484a4a49424444444446c647424444444448c84a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c2b2d2e2e28282628282cac28241f1e201a1a1a1a1aff20ff2024241a1a1a1a1aff20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2cffffff3c3c3b3c363c3a3b3c383cff38b83db940ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c363636363438b83cff40ff4444ff44444444444444403c383c3a3bff403c363636322e2e2c2826282828ff2d2fab2c2b2d2e2eff3232ff36ff3a3c3bff40ff44444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e2c28281a1a1a1a1aff20201c20ff241e201a1a1a1a1aff201fff1e2424ff2828ff2d2e2eff2bab3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824241e201a1a1a1a1aff201f219d24201d201f1a1a1a1a18ffffff2828ff2d2e2e2e2a2dff2aaa2c2828282828ff2d2e2eff32ff363636ff3cff403a3b3c3636363634ff393cff40ff44444444403a3b3c3632322e2e2e2a2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c3634363636ff393c3a3bff403c363c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c393c3a3b3c2d2e2e2c2828282828ffff323232282828201d201f1a1a1a1a18ffff2424201a1a1a1a1aff201f1e219d24ff28ff2828282828ff2d2e2e2e2a2d2e2e2eff2aaaff36363636ff3c3a3bff3cbc39b9403c363636343638b8393c3a3b3db940ff4444ff4a4a484444424444ff49444442444446c647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand178 : SeedCover 384375000000 385416666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 596
      0x484a4a49424444444446c647424444444448c84a4a494444403a3b3c363634363638b8393cff3c403c3b3c363636362d2e2e2c2b2d2e2e28282628282cac28242024241a1a1a1a1aff20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2cffffff3c3c3b3c363c3a3b3c383cff38b83db940ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c363636363438b83cff40ff4444ff44444444444444403c383c3a3bff403c363636322f2c2b2d2e2eff3232ff36ff3a3c3bff40ff44444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2dff2c2b2d2e2e28282826282cac28281a1a1a1a1aff20201c20ff241e2424ff2828ff2d2e2eff2bab3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824242124201d201f1a1a1a1a18ffffff2828ff2828282828ff2d2e2e2e2a2dff2aaa2c2828282828ff2d2e2eff32ff363636ff3cff403a3b3c3636363634ff393cff40ff44444444403a3b3c3632322e2e2e2a2dff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c3634363636ff393c3a3bff403c363c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c393c3a3b3c2d2e2e2c2828282828ffff323232282828201d201f1a1a1a1a18ffff24242124ff28ff2828282828ff2d2e2e2e2a2d2e2e2eff2aaaff36363636ff3c3a3bff3cbc39b9403c363636343638b8393c3a3b3db940ff4444ff4a4a4a4444424444ff49444442444446c647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand179 : SeedCover 385416666666 386458333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 620
      0x484a4a49424444444446c647424444444448c84a4a494444403a3b3c363636363638b8393cff3c403c3b3c363636362d2e2e28282628282cac2b2d2e2e2828262828ff28242024241a1a1a1a1aff20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383c3a3b3c383cff38b83db940ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c363636363438b83cff40ff4444ff44444444444444403c383c3a3bff403c363636322f2c2b2d2e2eff3232ff36ff3a3c3bff40ff44444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2e2828282628ff28281a1a1a1a1aff20201c20ff241e2424ff2828ff2d2e2eff2bab3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e282824242124201d201f1a1a1a1a18ffffff2828ff2828282828ff2e2e2e2a2828282828ff2dff2aaa2c2828282828ff2d2e2eff2c32ff363636ff3cff403a3b3c3636363636ff393cff40ff44444444403a3b3c3632322e2e2e2a2dff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c3636363636ff393c3a3bff403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c393c3a3b3c2d2e2e2c2828282828ffff2c323232282828201d201f1a1a1a1a18ffff24242124ff28ff2828282828ff2e2e2e2a2828282828ff2d2e2e2eff2aaaff36363636ff3c3a3bff3cbc39b9403c363636363638b8393c3a3b3db940ff4444ff4a4a4a4444424444ff49444442444446c647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup08 : SeedCover 365625000000 386458333333 :=
  (SeedCover.join (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand160 certifiedBand161) (SeedCover.join certifiedBand162 (SeedCover.join certifiedBand163 certifiedBand164))) (SeedCover.join (SeedCover.join certifiedBand165 certifiedBand166) (SeedCover.join certifiedBand167 (SeedCover.join certifiedBand168 certifiedBand169)))) (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand170 certifiedBand171) (SeedCover.join certifiedBand172 (SeedCover.join certifiedBand173 certifiedBand174))) (SeedCover.join (SeedCover.join certifiedBand175 certifiedBand176) (SeedCover.join certifiedBand177 (SeedCover.join certifiedBand178 certifiedBand179)))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand180 : SeedCover 386458333333 387500000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=11)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 546
      0x484a4a49424444444446c647424444444448c84a4a494444403a3b3c363636363638b8393cff3c403c3b3c363636362d2e2e28282628282cac2b2d2e2e2828262828ff28242024241a1a1a1a1aff20201c20ffff282828ffff2bab3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c363636363438b83c3db940ff4444ff44444444444444403c383c3a3bff403c363636322f2c2b2d2e2eff3232ff36ff3a3c3bff40ff44444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2eff3232ff36ff3c3c3bff40ff4444ff45c342c24a4a484444403a3b3c3632322e2e2e2a2828282828ff2dff2c2828282828ff2d2e2eff2c32ff363636ff3cff403a3b3c3636363636ff393cff40ff44444444403a3b3c3632322e2e2e2a2dff2e32ff363636ff3cff403a3b3c393cff40ff44444444424444ff43c344c44444403c3636363636ff393c3a3bff3a403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2c323232282828201d201f1a1a1a1a18ffff24242124ff28ff2828282828ff2e2e2e2a2828282828ff2d2e2e2eff2aaaff36363636ff3c3a3b3cbc39b9403c363636363638b8393c3a3b3db940ff4444ff4a4a4a4444424444ff49444442444446c647484a4a494ec74aca46c649c748c847c74bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand181 : SeedCover 387500000000 388541666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 410
      0x484a4a49424444444446c647424444444448c84a4a494444403a3b3c363636363638b8393cff3c403c3b3c363636362d2e2e28282628282cac2bff3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c363636363438b83c3db940ff4444ff44444444444444403c363436363638b83c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2eff3232ff36ff3c3c3bff40ff4444ff45c34a4a484444403a3b3c3632322e2e2e2a2828282828ff2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c3636363636ff393cff40ff44444444424444ff44c44444403c3636363636ff393c3a3bff3a403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2e3232322a2828282828ff2d2e2e2effff36363636ff3c3a3b3cbc39b9403c363636363638b8393c3a3b3db940ff4444ff4a4a4a4444444444ff49444442444446c647484a4a494ec74a47c746c649c748c847c7464bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand182 : SeedCover 388541666666 389583333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 414
      0x484a4a49424444444446c647484a4a4947424444444448c84a4a494444403a3b3c3636363636ff3cff3c403c3b3c363636362d2e2e28282628282cac2bff3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363634ff3c3db940ff4444ff44444444444444403c3634363636ff3c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2eff3232ff36ff3c3c3bff40ff4444ff45c34a4a484444403a3b3c3632322e2e2e2a2828282828ff2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff44444444424444ff44c44444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2e3232322a2828282828ff2d2e2e2effff36363636ff3c3a3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a4444444444ff49444a4a4a49444442444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand183 : SeedCover 389583333333 390625000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 414
      0x484a4a49424444444446c647484a4a4947424444444448c84a4a494444403a3b3c3636363636ff3cff3c403c3b3c363636362d2e2e28282628282cac2bff3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363634ff3c3db940ff4444ff44444444444444403c3634363636ff3c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2eff3232ff36ff3c3c3bff40ff4444ff45c34a4a484444403a3b3c3632322e2e2e2a2828282828ff2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff44444444424444ff44c44444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2e3232322a2828282828ff2d2e2e2effff36363636ff3c3a3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a4444444444ff49444a4a4a49444442444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand184 : SeedCover 390625000000 391666666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 416
      0x484a4a49424444444446c647484a4a4947424444444448c84a4a494444403a3b3c3636363636ff3cff3c403c3b3c363636362d2e2e28282628282cac2bff3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363634ff3c3db940ff4444ff44444444444444403c3634363636ff3c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2eff3232ff36ff3c3c3bff40ff4444ff4245c34a4a484444403a3b3c3632322e2e2e2a2828282828ff2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff44444444424444ff4443c34444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2e3232322a2828282828ff2d2e2e2effff36363636ff3c3a3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a4444444444ff49444a4a4a49444442444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand185 : SeedCover 391666666666 392708333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 452
      0x484a4a49424444444446c647484a4a4947424444444448c84a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3b3c363636362d2e2e28282628282cac2bff3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363634ff3c3db940ff4444ff444444444444444444444444403c3634363636ff3c3a3bff403c363636322e2e2c2828282828ff2d2fab28282826282cac2b2d2e2eff3232ff36ff3c3c3636363636ff3bff40ff4444ff42c245c34a4a4844444036363636343aba3b3c3632322e2e2e2a2828282828ff2dff2c2828282828ff2d2e2eff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff444444444044444444424444ff44c443c34444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444424444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2e3232322a2828282828ff2d2e2e2effff36363636ff3c36363436363aba3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a4444444444ff49464a4a4a49444442444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand186 : SeedCover 392708333333 393750000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 426
      0x484a4a49424444444446c647484a4a4947424444444448c84a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3b3c363636362d2e2e2828262828ff2bff3232322828282828ff2d2e2e2c2fabffff3c3c3b3c383cff38b83d40ff4444ff4244444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363634ff3c3db940ff4444ff444444444444444444444444403c3634363636ff3c3a3bff403c363636322f2828282628ff2b2d2e2eff3232ff36ff3c3c3636363636ff3bff40ff4444ff42c245c34a4a4844444036363636343aba3b3c3632322e2e2e2a2828282828ffff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff444444444044444444424444ff44c443c34444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444444444ff4444403c393c3a3b3c2d2e2e2c2828282828ffff2e3232322a2828282828ff2e2e2effff36363636ff3c36363436363aba3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a4444444444ff49464a4a4a49444442444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand187 : SeedCover 393750000000 394791666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 404
      0x484a4a49444444444446c647484a4a4947424444444448c84a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3b3c363636362d2e2e2828262828ff2bff3232322fffff3c3c3b3c383cff38b83d40ff4444ff4444444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363636ff3c3db940ff4444ff444444444444444444444444403c3634363636ff3c3a3bff403c363636322f2828282628ff2b2d2e2eff3232ff36ff3c3c3636363636ff3bff40ff4444ff42c245c34a4a4844444036363636343aba3b3c3632322e2e2e2a2828282828ffff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff444444444044444444424444ff44c443c34444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444444444ff4444403c393c3a3b3c2e3232322a2828282828ff2e2e2effff36363636ff3c36363436363aba3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a4444444444ff49464a4a4a49444444444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand188 : SeedCover 394791666666 395833333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 426
      0x484a4a49444444444446c647484a4a49474244444444424444444448c843c34a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3c363636362d2e2e2828262828ff2bff3232322fffff3c3c3636363636ff3b3c383cff38b83d40ff4444ff4444444444ff4a4a494444403a3b3c393c3cbc403a3b3c3636363636ff3c3db940ff4444ff444444444444444444444444403c3634363636ff3c3a3bff403c363636322f2828282628ff2b2d2e2eff3232ff36ff3c3c3636363636ffff40ff4444ff42c245c34a4a484444403636363634ff3b3c3632322e2e2e2a2828282828ffff2e32ff363636ff3cff403a3b3c3636363636ff3cff40ff444444444244444444424444ff44c443c34444403c3636363636ff3c3a3bff3c403c383c3c3bff3d40ff4444ff4a4a484444444444ff4444403c393c36363436363aba3b3c2e3232322a2828282828ff2e2e2effff36363636ff3c3636343636ff3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a44444444444444444444ff42c249464a4a4a49444444444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand189 : SeedCover 395833333333 396875000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=8)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 336
      0x484a4a49444444444446c647484a4a49474244444444424444444448c843c34a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3c363636362d2e2e2828262828ff2bff3232322fffff3c3c3636363636ff3b3c383cff38b83d40ff4444ff4444444444ff4a4a4944444036363636343aba3b3c393c3cbc403a3b3c3636363636ff3c3db940ff4444ff44444444444444444444ff42c2454a4a484444424444444442444444c443c34444403c3636363636ff3c3a3bff3c403c383c3c3636363636ff3bff3d40ff4444ff4a4a484444444444ff4444403c393c36363436363aba3b3c2e3232322a2828282828ff2e2e2effff36363636ff3c3636343636ff3b3cbc39b9403c3636363636ff3c3a3b3db940ff4444ff4a4a4a44444444444444444444ff42c249464a4a4a49444444444446c647484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand190 : SeedCover 396875000000 397916666666 :=
  SeedCover.of_band (by decide) (A:=39) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 278
      0x484a4a494444444444ff484a4a49474244444444424444444448c843c34a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3b3c383cff40ff4444ff4444444444ff4a4a4944444036363636343aba3b3c393c3cbc403c3b3c383c3a3b3c3636363636ff3cff3db940ff4444ff44444444444444444444ff42c2454a4a484444424444444442444444c443c34444403c3636363636ff3c3a3b3c393c3a3bff3cbc403c383c3c3636363636ff3bff3d40ff4444ff4a4a484444444444ff4444403c393c36363436363aba3bff403c3636363636ff3c3a3b3db940ff4444ff4a4a4a44444444444444444444ff42c249464a4a4a494444444444ff484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand191 : SeedCover 397916666666 398958333333 :=
  SeedCover.of_band (by decide) (A:=39) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 280
      0x484a4a494444444444ff484a4a49474244444444424444444448c843c34a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3b3c383cff40ff4444ff4444444444ff4a4a4944444036363636343aba3b3c393c3cbc403c3b3c383c3a3b3c3636363636ff3cff3db940ff4444ff4444444444444444444444ff42c2454a4a484444424444444442444444c443c34444403c3636363636ff3c3a3b3c393c3a3bff3cbc403c383c3c3636363636ff3bff3d40ff444445c34a4a484444444444ff4444403c393c36363436363aba3bff403c3636363636ff3c3a3b3db940ff4444ff4a4a4a44444444444444444444ff42c249464a4a4a494444444444ff484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem certifiedBand192 : SeedCover 398958333333 400000000000 :=
  SeedCover.of_band (by decide) (A:=39) (F:=5)
    (Sweep.tapeCheck_sound (fuel:=32) (tape:=Sweep.bytes 304
      0x484a4a494444444444ff484a4a49474244444444424444444448c843c34a4a494444403a3b3c3636363636ff3cff3c403c3636363636ff3b3c383cff40ff4444ff4444444444ff4a4a4944444036363636343aba3b3c3636363636ff393c3cbc403c3b3c363636363438b83c3a3b3c3636363636ff3cff3db940ff4444ff4444444444444444444444ff42c2454a4a484444424444444442444444c443c34444403c3636363636ff3c3a3b3c3636363636ff393c3a3bff3cbc403c363636343638b83c3c3636363636ff3bff3d40ff444445c34a4a484444444444ff4444403c393c36363436363aba3bff403c3636363636ff3c3a3b3db940ff4444ff4a4a4a44444444444444444444ff42c249464a4a4a494444444444ff484a4a494ec74aca47c746c649c748c847c746c64bc74e) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkedGroup09 : SeedCover 386458333333 400000000000 :=
  (SeedCover.join (SeedCover.join (SeedCover.join certifiedBand180 (SeedCover.join certifiedBand181 certifiedBand182)) (SeedCover.join certifiedBand183 (SeedCover.join certifiedBand184 certifiedBand185))) (SeedCover.join (SeedCover.join certifiedBand186 (SeedCover.join certifiedBand187 certifiedBand188)) (SeedCover.join (SeedCover.join certifiedBand189 certifiedBand190) (SeedCover.join certifiedBand191 certifiedBand192))))
end HeptagonalAnnulus.Grouped

namespace HeptagonalAnnulus.Grouped
theorem explicitSeedCover : SeedCover 200000000000 400000000000 :=
  (SeedCover.join (SeedCover.join (SeedCover.join checkedGroup00 checkedGroup01) (SeedCover.join checkedGroup02 (SeedCover.join checkedGroup03 checkedGroup04))) (SeedCover.join (SeedCover.join checkedGroup05 checkedGroup06) (SeedCover.join checkedGroup07 (SeedCover.join checkedGroup08 checkedGroup09))))

theorem two_representations_from_10_pow_23 {n : ℕ} (h : 10^23 ≤ n) : TwoPractical n :=
  ten_pow_23 explicitSeedCover h
end HeptagonalAnnulus.Grouped

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1.H4 := by
  intro n hn
  exact HeptagonalAnnulus.two_le_ncard (HeptagonalAnnulus.Grouped.two_representations_from_10_pow_23 hn)
