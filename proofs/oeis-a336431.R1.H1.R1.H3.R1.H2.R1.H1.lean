import OMAReductions.R_oeis_a336431_R1_H1_R1_H3_R1_H2_R1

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

namespace HeptagonalAnnulus.PrimeFormal

/-- A single bit test on the input residue is enough to test this prime. -/
def hitAt (row : ℕ × ℕ) (n : ℕ) : Bool := row.2.testBit (n % row.1)

def safeAt (row : ℕ × ℕ) : Prop :=
  ∀ n, 9765625000 ≤ n → hitAt row n = true → TwoPractical n

def checkTable (p mask : ℕ) (paired : Bool) (roots : List ℕ) : Bool :=
  (List.range p).all fun a =>
    let w : ℤ := (roots[a]?.getD 0 : ℕ)
    !mask.testBit a || (decide ((p:ℤ) ∣ w^2-(40*(a:ℤ)+9)) &&
      (!paired || decide (¬ (p:ℤ) ∣ w)))

theorem safe_of_table {p mask : ℕ} {paired : Bool} {roots : List ℕ} (hp : 0 < p)
    (checked : checkTable p mask paired roots = true)
    (solve : ∀ (n : ℕ) (w : ℤ), (p:ℤ) ∣ w^2-(40*(n:ℤ)+9) →
      (paired = true → ¬ (p:ℤ) ∣ w) → 9765625000 ≤ n → TwoPractical n) : safeAt (p,mask) := by
  intro n hn hit
  let a := n%p
  have ha : a < p := Nat.mod_lt _ hp
  have hm : mask.testBit a = true := hit
  let w : ℤ := (roots[a]?.getD 0 : ℕ)
  have row := List.all_eq_true.mp checked a (List.mem_range.mpr ha)
  change (!mask.testBit a || (decide ((p:ℤ) ∣ w^2-(40*(a:ℤ)+9)) &&
      (!paired || decide (¬ (p:ℤ) ∣ w)))) = true at row
  rw [hm] at row
  have data : ((p:ℤ) ∣ w^2-(40*(a:ℤ)+9)) ∧
      (!paired || decide (¬ (p:ℤ) ∣ w)) = true := by simpa using row
  obtain ⟨d,hd⟩ := data.1
  have split : (a:ℤ)+(p:ℤ)*((n/p:ℕ):ℤ)=(n:ℤ) := by exact_mod_cast Nat.mod_add_div n p
  apply solve n w _ _ hn
  · exact ⟨d-40*((n/p:ℕ):ℤ),by linear_combination hd-40*split.symm⟩
  · intro h
    simpa [h] using data.2

def safeRows (rows : List (ℕ × ℕ)) := ∀ r ∈ rows, safeAt r

theorem safeRows_nil : safeRows [] := by simp [safeRows]

theorem safeRows_cons {r : ℕ × ℕ} {rows : List (ℕ × ℕ)} (first : safeAt r) (rest : safeRows rows) :
    safeRows (r::rows) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact first
  · exact rest _ h

theorem any_hit {rows : List (ℕ × ℕ)} (valid : safeRows rows) {n : ℕ} (hn : 9765625000 ≤ n)
    (matched : rows.any (fun row => hitAt row n) = true) : TwoPractical n := by
  obtain ⟨r,hr,hm⟩ := List.any_eq_true.mp matched
  exact valid r hr n hn hm

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

def primeRows : List (ℕ × ℕ) := [
  (3,3),
  (7,83),
  (11,183),
  (13,443),
  (17,29847),
  (19,434611),
  (23,1326771),
  (29,243708091),
  (31,1225696219),
  (37,63548171219),
  (41,1122765794739),
  (43,3041325445779),
  (47,82346748158199),
  (53,112181821910487),
  (59,425521464322865811),
  (61,61999768686426835),
  (67,100937574703339858079)]

def primeHit (n : ℕ) : Bool := primeRows.any fun row => hitAt row n

theorem primeHit_of_mod3 {n : ℕ} (h : n%3 ≠ 2) : primeHit n = true := by
  have bound := Nat.mod_lt n (by decide : 0 < 3)
  have choices : n%3=0 ∨ n%3=1 := by omega
  have first : hitAt (3,3) n = true := by
    change (3:ℕ).testBit (n%3) = true
    rcases choices with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  change (hitAt (3,3) n || _) = true
  rw [first] <;> rfl

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

theorem table3 : checkTable 3 3 false [0, 1, 0] = true := by decide +kernel

theorem table7 : checkTable 7 83 false [3, 0, 0, 0, 1, 0, 2] = true := by decide +kernel

theorem table11 : checkTable 11 183 false [3, 4, 1, 0, 2, 0, 0, 5, 0, 0, 0] = true := by decide +kernel

theorem table13 : checkTable 13 443 false [3, 6, 0, 5, 0, 1, 0, 4, 2, 0, 0, 0, 0] = true := by decide +kernel

theorem table17 : checkTable 17 29847 false [3, 7, 2, 0, 4, 0, 0, 0, 0, 0, 1, 0, 8, 6, 5, 0, 0] = true := by decide +kernel

theorem table19 : checkTable 19 434611 false [3, 7, 0, 0, 6, 0, 0, 2, 5, 0, 0, 0, 0, 4, 0, 1, 0, 9, 8] = true := by decide +kernel

theorem table23 : checkTable 23 1326771 false [3, 7, 0, 0, 10, 5, 0, 6, 0, 1, 8, 9, 11, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0] = true := by decide +kernel

theorem table29 : checkTable 29 243708091 false [3, 7, 0, 10, 13, 8, 0, 12, 0, 0, 0, 0, 5, 6, 0, 0, 0, 14, 2, 0, 0, 0, 0, 1, 0, 9, 11, 4, 0] = true := by decide +kernel

theorem table31 : checkTable 31 1225696219 false [3, 7, 0, 6, 13, 0, 1, 14, 9, 11, 0, 0, 0, 8, 0, 12, 0, 10, 4, 5, 0, 0, 0, 0, 15, 0, 0, 2, 0, 0, 0] = true := by decide +kernel

theorem table37 : checkTable 37 63548171219 false [3, 7, 0, 0, 13, 0, 8, 17, 12, 6, 0, 0, 0, 14, 0, 0, 0, 0, 10, 0, 0, 0, 1, 2, 9, 11, 0, 4, 0, 0, 5, 18, 0, 16, 0, 15, 0] = true := by decide +kernel

theorem table41 : checkTable 41 1122765794739 true [3, 7, 0, 0, 13, 2, 0, 17, 1, 0, 9, 11, 0, 18, 6, 0, 0, 19, 14, 20, 0, 0, 0, 0, 0, 5, 0, 8, 0, 12, 15, 0, 10, 0, 4, 0, 0, 0, 0, 0, 16] = true := by decide +kernel

theorem table43 : checkTable 43 3041325445779 true [3, 7, 0, 0, 13, 0, 0, 17, 0, 5, 0, 0, 4, 20, 15, 0, 2, 1, 16, 9, 11, 0, 0, 0, 18, 0, 19, 10, 21, 0, 0, 0, 0, 0, 6, 0, 0, 0, 14, 8, 0, 12, 0] = true := by decide +kernel

theorem table47 : checkTable 47 82346748158199 true [3, 7, 18, 0, 13, 16, 22, 17, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 20, 8, 0, 12, 0, 6, 0, 0, 0, 14, 1, 0, 9, 11, 0, 0, 10, 0, 0, 19, 5, 21, 0, 2, 0, 15, 0, 0, 4] = true := by decide +kernel

theorem table53 : checkTable 53 112181821910487 true [3, 7, 6, 0, 13, 0, 14, 17, 8, 0, 12, 5, 0, 23, 0, 0, 15, 0, 26, 0, 0, 1, 0, 9, 11, 0, 25, 20, 4, 0, 19, 0, 21, 2, 16, 0, 0, 0, 0, 0, 0, 18, 24, 0, 0, 22, 10, 0, 0, 0, 0, 0, 0] = true := by decide +kernel

theorem table59 : checkTable 59 425521464322865811 true [3, 7, 0, 0, 13, 0, 0, 17, 0, 29, 0, 6, 28, 23, 0, 14, 0, 0, 27, 0, 0, 0, 2, 0, 5, 0, 20, 26, 0, 15, 18, 0, 0, 0, 22, 0, 0, 0, 0, 25, 4, 0, 0, 0, 0, 0, 16, 1, 10, 9, 11, 0, 0, 8, 24, 12, 19, 0, 21] = true := by decide +kernel

theorem table61 : checkTable 61 61999768686426835 true [3, 7, 0, 0, 13, 0, 26, 17, 0, 8, 0, 12, 1, 23, 9, 11, 10, 0, 27, 0, 4, 19, 0, 21, 0, 0, 16, 28, 0, 0, 0, 0, 0, 29, 24, 0, 30, 5, 2, 0, 0, 0, 15, 0, 0, 0, 18, 0, 0, 0, 22, 6, 25, 0, 20, 14, 0, 0, 0, 0, 0] = true := by decide +kernel

theorem table67 : checkTable 67 100937574703339858079 true [3, 7, 25, 14, 13, 0, 0, 17, 0, 0, 0, 28, 0, 23, 10, 26, 0, 32, 27, 0, 0, 0, 0, 0, 0, 2, 0, 33, 0, 0, 0, 0, 4, 18, 30, 0, 0, 22, 16, 0, 1, 0, 9, 11, 0, 0, 24, 0, 0, 19, 0, 21, 0, 0, 5, 20, 0, 0, 0, 15, 8, 29, 12, 0, 31, 0, 6] = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal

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

namespace HeptagonalAnnulus.PrimeFormal

open ArithmeticFunction PracticalComplements
open scoped ArithmeticFunction.sigma

def BankArc (lo hi Q : ℕ) (x : ℝ) : Prop :=
  ∃ (q r : ℕ) (j : ℤ), 0<q ∧ q∣Q ∧ practical q ∧
    5*hi^2+3*r≤5*r^2+2*q*(σ 1 q+1) ∧
    (r:ℝ)≤|x-2*(q:ℝ)*(j:ℝ)| ∧ |x-2*(q:ℝ)*(j:ℝ)|≤((lo-1:ℕ):ℝ)

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeRoots

theorem discriminant_identity (n : ℕ) (k : ℤ) :
    (10*k-3)^2-(40*(n:ℤ)+9) = -20*residual n k := by
  unfold residual
  ring

/-- A square discriminant, including zero, gives a root at an odd modulus coprime to 10. -/
theorem of_discriminant {n : ℕ} {p x : ℤ} (cop : IsCoprime (10:ℤ) p)
    (square : p ∣ x^2-(40*(n:ℤ)+9)) :
    ∃ k : ℤ, p ∣ residual n k ∧ p ∣ (10*k-3)-x := by
  obtain ⟨u,v,hu⟩ := cop
  obtain ⟨d,hd⟩ := square
  let k:=u*(x+3)
  have hlin : (10*k-3)-x = p*(-v*(x+3)) := by
    dsimp [k]
    linear_combination (x+3)*hu
  let t:=d+(-v*(x+3))*(10*k-3+x)
  have hs : (10*k-3)^2-(40*(n:ℤ)+9)=p*t := by
    dsimp [t]
    linear_combination hd+(10*k-3+x)*hlin
  have hv : -20*residual n k=p*t := (discriminant_identity n k).symm.trans hs
  have hbez : 20*(5*u^2)+p*(v*(1+10*u))=1 := by
    linear_combination (1+10*u)*hu
  refine ⟨k,⟨-(5*u^2)*t+v*(1+10*u)*residual n k,?_⟩,⟨_,hlin⟩⟩
  linear_combination -(residual n k)*hbez-(5*u^2)*hv

/-- Intersect a shift class at M with a prescribed root at the coprime odd factor p. -/
theorem join_classes {M p y x : ℤ} (cop : IsCoprime M p) :
    ∃ z : ℤ, M∣z-y ∧ p∣z-x := by
  obtain ⟨u,v,h⟩ := cop
  let z := y+M*u*(x-y)
  refine ⟨z,⟨u*(x-y),by dsimp [z];ring⟩,⟨-v*(x-y),?_⟩⟩
  dsimp [z]
  linear_combination (x-y)*h

end HeptagonalAnnulus.PrimeRoots

namespace HeptagonalAnnulus.PrimeFormal

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

theorem res_congr {m x y : ℤ} (n : ℕ) (h : x ≡ y [ZMOD m]) :
    residual n x ≡ residual n y [ZMOD m] :=
  Int.ModEq.rfl.sub (h.mul ((h.mul_left 5).sub Int.ModEq.rfl))

theorem coprime_root_pair {n : ℕ} {M p y x : ℤ} (cop : IsCoprime M p)
    (dy : 2 ∣ M) (atM : M ∣ residual n y) (atP : p ∣ residual n x) :
    ∃ z : ℤ, z%2=y%2 ∧ M*p ∣ residual n z ∧ p ∣ z-x := by
  obtain ⟨z,hzy,hzx⟩:=PrimeRoots.join_classes (y:=y) (x:=x) cop
  have hm : y ≡ z [ZMOD M] := Int.modEq_iff_dvd.2 hzy
  have hp : x ≡ z [ZMOD p] := Int.modEq_iff_dvd.2 hzx
  exact ⟨z,(hm.of_dvd dy).eq.symm,cop.mul_dvd ((res_congr n hm).dvd_iff.1 atM)
    ((res_congr n hp).dvd_iff.1 atP),hzx⟩

theorem dyadic_practical (h : ℕ) {q : ℕ} (hq : 0 < q) (pq : practical q) :
    practical (2^h*q) := by
  induction h with
  | zero => simpa using pq
  | succ h ih =>
    have pos : 0 < 2^h*q := by positivity
    have lower := whole_le_sigma pos
    have ok := practical_mul_sigma (j:=2) ih pos (by decide) (by omega)
    simpa only [pow_succ,Nat.mul_right_comm] using ok

theorem use_arc {lo hi Q h n : ℕ} {z : ℤ} (hlo : 0 < lo)
    (hd : 2*((2^h*Q:ℕ):ℤ) ∣ residual n z)
    (ha : BankArc lo hi Q ((z:ℝ)/(2^h:ℕ)))
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) :
    ∃ k : ℤ, k%2=z%2 ∧ witness n k := by
  let s : ℕ := 2^h
  let x : ℝ := (z:ℝ)/s
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hsI : (1:ℤ) ≤ s := by exact_mod_cast hs
  obtain ⟨q,r,j,hq,hqQ,pq,coef,lower,upper⟩ := ha
  let m := s*q
  have hm : 0 < m := Nat.mul_pos hs hq
  have hdv : 2*(m:ℤ) ∣ 2*((s*Q:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left s hqQ)
  let k := z-2*(m:ℤ)*j
  have hc : k ≡ z [ZMOD 2*(m:ℤ)] := Int.modEq_iff_dvd.2 ⟨j, by dsimp [k]; ring⟩
  have hk := (res_congr n hc).dvd_iff.2 (hdv.trans hd)
  refine ⟨k,(hc.of_dvd (dvd_mul_right 2 (m:ℤ))).eq,?_⟩
  have rel : (k:ℝ)=(s:ℝ)*(x-2*(q:ℝ)*(j:ℝ)) := by
    dsimp [k,x,m]; push_cast; field_simp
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
  let cap:=σ 1 q+1
  have hh := radial_bounds (n:=n) (s:=(s:ℤ)) (l:=(lo:ℤ)) (h:=(hi:ℤ)) (r:=(r:ℤ))
    (q:=(q:ℤ)) (cap:=(cap:ℤ)) hsI (by positivity) (by exact_mod_cast low)
    (by exact_mod_cast high) (by exact_mod_cast coef) ablo abhi
  have hcap : s*cap ≤ σ 1 m+1 := dyadic_capacity h hq
  have hcapZ : (s:ℤ)*(cap:ℤ) ≤ ((σ 1 m:ℕ):ℤ)+1 := by exact_mod_cast hcap
  apply witness_of_capacity hm (dyadic_practical h hq pq) hk hh.1
  have hz : (m:ℤ)=(s:ℤ)*q := by simp [m]
  have bound : residual n k ≤ 2*(m:ℤ)*((s:ℤ)*(cap:ℤ)) := by
    simpa only [←hz] using hh.2
  exact bound.trans (mul_le_mul_of_nonneg_left hcapZ (by positivity : 0 ≤ 2*(m:ℤ)))

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

theorem residual_of_phase {n : ℕ} {p x k : ℤ} (cop : IsCoprime (10:ℤ) p)
    (sq : p ∣ x^2-(40*(n:ℤ)+9)) (phase : p ∣ (10*k-3)-x) : p ∣ residual n k := by
  obtain ⟨u,hu⟩:=phase
  obtain ⟨v,hv⟩:=sq
  have h : p ∣ -20*residual n k := by
    rw [←PrimeRoots.discriminant_identity]
    refine ⟨v+u*(10*k-3+x),?_⟩
    linear_combination hv+(10*k-3+x)*hu
  have h10 : IsCoprime ((2:ℤ)*5) p := by norm_num; exact cop
  have h20 : IsCoprime p (20:ℤ) := by
    simpa using (((IsCoprime.mul_left_iff.mp h10).1.mul_left cop).symm)
  apply h20.dvd_of_dvd_mul_left
  simpa using (dvd_neg.mpr h)

/-- Preserve the smooth component and choose the other discriminant root modulo p. -/
theorem opposite_root {n : ℕ} {M p z w j : ℤ} (cop : IsCoprime M p)
    (invertible : IsCoprime (10:ℤ) p) (sq : p ∣ w^2-(40*(n:ℤ)+9))
    (smooth : M ∣ residual n z) (phase : p ∣ (10*z-3)-w)
    (shift : p ∣ 5*M*j+w) :
    M*p ∣ residual n z ∧ M*p ∣ residual n (z+M*j) := by
  have congruent : z ≡ z+M*j [ZMOD M] := Int.modEq_iff_dvd.2 ⟨j,by ring⟩
  have other : p ∣ (10*(z+M*j)-3)-(-w) := by
    obtain ⟨a,ha⟩:=phase
    obtain ⟨b,hb⟩:=shift
    exact ⟨a+2*b,by linear_combination ha+2*hb⟩
  have other_sq : p ∣ (-w)^2-(40*(n:ℤ)+9) := by simpa using sq
  exact ⟨cop.mul_dvd smooth (residual_of_phase invertible sq phase),
    cop.mul_dvd ((res_congr n congruent).dvd_iff.1 smooth) (residual_of_phase invertible other_sq other)⟩

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

/-- Choose the nonzero phase after dividing the discriminant root by the dyadic scale. -/
theorem normalized_phase {s p w : ℤ} (hp : 0 < p) (cop : IsCoprime s p) (hw : ¬p ∣ w) :
    ∃ r : ℕ, 0 < r ∧ (r:ℤ) < p ∧ p ∣ s*(r:ℤ)+w := by
  obtain ⟨u,v,hu⟩ := cop
  let a := -u*w
  let t := a%p
  have hnonneg : 0 ≤ t := Int.emod_nonneg _ hp.ne'
  have hsmall : t < p := Int.emod_lt_of_pos _ hp
  have sum := Int.emod_add_mul_ediv a p
  have hd : p ∣ s*t+w := by
    refine ⟨v*w-s*(a/p),?_⟩
    dsimp [t]
    have hsw : s*a+w=p*(v*w) := by dsimp [a]; linear_combination -w*hu
    linear_combination s*sum+hsw
  have hpos : 0 < t := by
    by_contra! hh
    have he : t=0 := by omega
    exact hw (by simpa [he] using hd)
  exact ⟨t.toNat,by omega,by simpa [Int.toNat_of_nonneg hnonneg] using hsmall,
    by simpa [Int.toNat_of_nonneg hnonneg] using hd⟩

/-- At the fixed parity, construct both master roots with the displacement picked by the bank. -/
theorem paired_master {n : ℕ} {M p y w j : ℤ} (cop : IsCoprime M p)
    (invertible : IsCoprime (10:ℤ) p) (square : p ∣ w^2-(40*(n:ℤ)+9))
    (even : 2 ∣ M) (smooth : M ∣ residual n y) (shift : p ∣ 5*M*j+w) :
    ∃ z : ℤ, z%2=y%2 ∧ (z+M*j)%2=y%2 ∧
      M*p ∣ residual n z ∧ M*p ∣ residual n (z+M*j) := by
  obtain ⟨x,_,hx⟩ := PrimeRoots.of_discriminant invertible square
  obtain ⟨z,hy,hz⟩ := PrimeRoots.join_classes (x:=x) (y:=y) cop
  have hcong : y ≡ z [ZMOD M] := Int.modEq_iff_dvd.2 hy
  have hnext : z ≡ z+M*j [ZMOD M] := Int.modEq_iff_dvd.2 ⟨j,by ring⟩
  have hphase : p ∣ (10*z-3)-w := by
    obtain ⟨v,hv⟩ := hx
    obtain ⟨u,hu⟩ := hz
    exact ⟨v+10*u,by linear_combination hv+10*hu⟩
  exact ⟨z,(hcong.of_dvd even).eq.symm,((hcong.trans hnext).of_dvd even).eq.symm,
    opposite_root cop invertible square ((res_congr n hcong).dvd_iff.1 smooth) hphase shift⟩

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

/-- A prime bank may choose a different smooth component for each nonzero residue. -/
def PairedBand (lo hi p : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → r < p → ∃ A F j : ℕ,
    ((p:ℤ) ∣ 5*((2*(2^A*5^F):ℕ):ℤ)*(j:ℤ)-(r:ℤ)) ∧
    ∀ x : ℝ, BankArc lo hi (2^A*5^F*p) x ∨
      BankArc lo hi (2^A*5^F*p) (x+((2*(2^A*5^F)*j:ℕ):ℝ))

theorem two_phase_two {lo hi p h n : ℕ} {w : ℤ} (hlo : 0 < lo) (hp : 0 < p)
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (square : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nw : ¬(p:ℤ) ∣ w) (bank : PairedBand lo hi p)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) : TwoPractical n := by
  let s : ℕ := 2^h
  have hs : 0 < s := by dsimp [s]; positivity
  have h10 : IsCoprime ((2:ℤ)*5) (p:ℤ) := by norm_num; exact cop
  obtain ⟨h2,h5⟩ := IsCoprime.mul_left_iff.mp h10
  have hsCop : IsCoprime (s:ℤ) (p:ℤ) := by
    dsimp [s]; push_cast; exact h2.pow_left
  obtain ⟨r,hr,hrp,hdiv⟩ := normalized_phase (by exact_mod_cast hp) hsCop nw
  obtain ⟨A,F,j,hj,cover⟩ := bank r hr (by exact_mod_cast hrp)
  let D : ℕ := 2^A*5^F
  let M : ℤ := 2*(s:ℤ)*(D:ℤ)
  have hD : s*D=2^(h+A)*5^F := by dsimp [s,D]; rw [pow_add]; ring
  have hM : IsCoprime M (p:ℤ) := by
    dsimp [M,s,D]; push_cast
    exact (h2.mul_left h2.pow_left).mul_left (h2.pow_left.mul_left h5.pow_left)
  have mEven : 2 ∣ M := by dsimp [M]; exact ⟨(s:ℤ)*D,by ring⟩
  have shift : (p:ℤ) ∣ 5*M*(j:ℤ)+w := by
    change (p:ℤ) ∣ 5*((2*D:ℕ):ℤ)*(j:ℤ)-(r:ℤ) at hj
    obtain ⟨a,ha⟩ := hj
    obtain ⟨b,hb⟩ := hdiv
    refine ⟨(s:ℤ)*a+b,?_⟩
    dsimp [M]; push_cast at ha
    linear_combination (s:ℤ)*ha+hb
  have same (E : Fin 2) : ∃ k : ℤ, k%2=E.val ∧ witness n k := by
    obtain ⟨y,hy,_,_,hroot⟩ := centered_roots n (h+A) F (s*D) hD E
    have dsmall : M ∣ 2*((2*(s*D):ℕ):ℤ) := by
      refine ⟨2,?_⟩; dsimp [M]; push_cast; ring
    obtain ⟨z,hz,hzz,atZ,atZZ⟩ := paired_master (j:=(j:ℤ)) hM cop square mEven
      (dsmall.trans hroot) shift
    have full : M*(p:ℤ)=2*((2^h*(D*p):ℕ):ℤ) := by dsimp [M,s]; push_cast; ring
    rw [full] at atZ atZZ
    have eqShift : ((z+M*(j:ℤ):ℤ):ℝ)/(s:ℝ)=(z:ℝ)/s+((2*D*j:ℕ):ℝ) := by
      have hsR : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      dsimp [M]; push_cast; field_simp <;> ring
    rcases cover ((z:ℝ)/s) with left|right
    · obtain ⟨k,hk,hw⟩ := use_arc hlo atZ left low high
      exact ⟨k,hk.trans (hz.trans hy),hw⟩
    · change BankArc lo hi (D*p) ((z:ℝ)/s+((2*D*j:ℕ):ℝ)) at right
      rw [←eqShift] at right
      obtain ⟨k,hk,hw⟩ := use_arc hlo atZZ right low high
      exact ⟨k,hk.trans (hzz.trans hy),hw⟩
  obtain ⟨x,hx,t,ht,pt,ex⟩ := same 0
  obtain ⟨y,hy,u,hu,pu,ey⟩ := same 1
  have hd : x ≠ y := by rintro rfl; omega
  refine ⟨x,y,t,u,hd,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hd (G_injective (by omega))

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

def PairedRange (p L H : ℕ) : Prop :=
  ∀ i : ℕ, L ≤ i → i < H →
    ∃ lo hi : ℕ, 0 < lo ∧ lo ≤ i ∧ i < hi ∧ PairedBand lo hi p

theorem PairedRange.of_band {p lo hi : ℕ} (hp : 0 < lo)
    (bank : PairedBand lo hi p) : PairedRange p lo hi :=
  fun _ h1 h2 => ⟨lo,hi,hp,h1,h2,bank⟩

theorem PairedRange.join {p a b c : ℕ} (left : PairedRange p a b) (right : PairedRange p b c) :
    PairedRange p a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact left i ha hb
  · exact right i (by omega) hc

theorem paired_octave {p B n : ℕ} {w : ℤ} (hB : 0 < B) (H : PairedRange p B (2*B))
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (square : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nw : ¬(p:ℤ) ∣ w) (hn : 5*B^2 ≤ 2*n) : TwoPractical n := by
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
  obtain ⟨lo,hi,hlo,hli,hiu,hband⟩ := H (R/s) hlow hhi
  have hsl : s*lo ≤ R := by
    simpa only [Nat.mul_comm lo s] using (Nat.le_div_iff_mul_le hs).1 hli
  have hsh : R < s*hi := by
    simpa only [Nat.mul_comm hi s] using (Nat.div_lt_iff_lt_mul hs).1 hiu
  have ls := (Nat.le_div_iff_mul_le (by decide : 0 < 5)).1 (Nat.le_sqrt'.1 hsl)
  have us := (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).1 (Nat.sqrt_lt'.1 hsh)
  have hp : 0 < p := by
    by_contra! hp
    have he : p=0 := by omega
    subst p
    obtain ⟨u,v,eq⟩ := cop
    norm_num at eq <;> omega
  exact two_phase_two (h:=h) hlo hp cop square nw hband (by simpa only [Nat.mul_comm _ 5] using ls)
    (by simpa only [Nat.mul_comm _ 5] using us.le)

theorem seven_prime_start {p n : ℕ} {w : ℤ} (H : PairedRange p 62500 125000)
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (square : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nw : ¬(p:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  paired_octave (B:=62500) (by decide) H cop square nw (by omega)

end HeptagonalAnnulus.PrimeFormal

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

namespace HeptagonalAnnulus.PrimeFormal

open ArithmeticFunction PracticalComplements PracticalPentagonal Sweep
open scoped ArithmeticFunction.sigma

def master (p u v a b : ℕ) := 2^(u+a)*5^(v+b)*p

def radius (hi q sig : ℕ) : ℕ :=
  let target := 5*hi^2-2*q*(sig+1)
  if target=0 then 0 else
  let r := (3+Nat.sqrt (9+20*target))/10
  if 5*hi^2+3*r ≤ 5*r^2+2*q*(sig+1) then r else r+1

def arcs (lo hi Q q sig : ℕ) : List Row :=
  let r := radius hi q sig
  let out := lo-1
  if q∣Q ∧ r≤out ∧ 5*hi^2+3*r ≤ 5*r^2+2*q*(sig+1) then
    if r=0 then [⟨2*(q:ℤ),-(out:ℤ),out⟩] else
    [⟨2*(q:ℤ),r,out⟩,⟨2*(q:ℤ),-(out:ℤ),-(r:ℤ)⟩]
  else []

private theorem interval_sound {lo hi Q q r : ℕ} {l u : ℤ}
    (hq : 0 < q) (hd : q∣Q) (hp : practical q)
    (hr : 5*hi^2+3*r≤5*r^2+2*q*(σ 1 q+1))
    (ha : ∀ w : ℝ, (l:ℝ)≤w → w≤(u:ℝ) →
      (r:ℝ)≤|w| ∧ |w|≤((lo-1:ℕ):ℝ)) :
    SoundRow (BankArc lo hi Q) (2*(Q:ℤ)) ⟨2*(q:ℤ),l,u⟩ := by
  obtain ⟨d,hQ⟩ := hd
  intro j x hxl hxu m
  change ((l+2*(q:ℤ)*j:ℤ):ℝ)≤x at hxl
  change x<((u+2*(q:ℤ)*j:ℤ):ℝ) at hxu
  have hw := ha (x-2*(q:ℝ)*j) (by push_cast at hxl; linarith) (by push_cast at hxu; linarith)
  refine ⟨q,r,j+(d:ℤ)*m,hq,⟨d,hQ⟩,hp,hr,?_⟩
  have h : x+↑(2*(Q:ℤ)*m)-2*(q:ℝ)*(↑(j+(d:ℤ)*m:ℤ):ℝ) = x-2*(q:ℝ)*j := by
    rw [hQ]; push_cast; ring
  rw [h]
  exact hw

private theorem arcs_sound {lo hi Q q sig : ℕ} (hq : 0 < q) (hp : practical q)
    (hs : sig=σ 1 q) {s} (hm : s∈arcs lo hi Q q sig) :
    SoundRow (BankArc lo hi Q) (2*(Q:ℤ)) s := by
  unfold arcs at hm
  dsimp only at hm
  split at hm
  next h =>
    obtain ⟨hd,_,hr⟩ := h
    have hh : 5*hi^2+3*radius hi q sig ≤ 5*(radius hi q sig)^2+2*q*(σ 1 q+1) := by
      simpa only [←hs] using hr
    split at hm
    next hz =>
      simp only [List.mem_singleton] at hm
      subst s
      apply interval_sound hq hd hp hh
      intro w hl hu
      rw [hz]
      exact ⟨by simpa only [Nat.cast_zero] using (abs_nonneg w), abs_le.mpr ⟨by simpa using hl,by simpa using hu⟩⟩
    next =>
      simp at hm
      rcases hm with rfl|rfl
      · apply interval_sound hq hd hp hh
        intro w hl hu
        have hw : 0 ≤ w := le_trans (Nat.cast_nonneg (radius hi q sig)) (by simpa using hl)
        rw [abs_of_nonneg hw]
        exact ⟨by simpa using hl,by simpa using hu⟩
      · apply interval_sound hq hd hp hh
        intro w hl hu
        have hw : w≤0 := by push_cast at hu; have := (radius hi q sig).cast_nonneg (α:=ℝ); linarith
        rw [abs_of_nonpos hw]
        push_cast at *
        constructor <;> linarith
  next => simp at hm

def candidates (lo hi Q p e f : ℕ) : List Row :=
  let m := 2^e*5^f
  let sig := smoothSigma e f
  if 2≤e then
    arcs lo hi Q m sig ++
      if m.Coprime p ∧ p ≤ sig+1 then arcs lo hi Q (m*p) (sig*(p+1)) else []
  else []

private theorem candidates_sound {lo hi Q p e f : ℕ} (hp : p.Prime) {s}
    (hs : s∈candidates lo hi Q p e f) : SoundRow (BankArc lo hi Q) (2*(Q:ℤ)) s := by
  unfold candidates at hs
  dsimp only at hs
  split at hs
  next he =>
    have h4 : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) he
    have hpr := practical_base e f 5 Nat.prime_five (by omega)
    have hsigma := smoothSigma_eq e f
    rcases List.mem_append.mp hs with left|right
    · exact arcs_sound (by positivity) hpr hsigma left
    · split at right
      next h =>
        have hpr' := practical_mul_sigma hpr (by positivity) hp.pos (by omega)
        have hprime : σ 1 p=p+1 := by
          simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
        have hsig' : smoothSigma e f * (p+1) = σ 1 ((2^e*5^f)*p) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime h.1,hsigma,hprime]
        exact arcs_sound (Nat.mul_pos (by positivity) hp.pos) hpr' hsig' right
      next => simp at right
  next => simp at hs

def bankRows (lo hi p u v a b : ℕ) : List Row :=
  (List.range (a+1)).flatMap fun i =>
    (List.range (b+1)).flatMap fun j =>
      candidates lo hi (master p u v a b) p (u+i) (v+j)

theorem bankRows_sound {lo hi p u v a b : ℕ} (hp : p.Prime)
    {s} (h : s∈bankRows lo hi p u v a b) :
    SoundRow (BankArc lo hi (master p u v a b)) (2*(master p u v a b:ℤ)) s := by
  obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,hs'⟩ := List.mem_flatMap.mp hs
  exact candidates_sound hp hs'

/-- Reflect a single interval advance that repeatedly takes the furthest certified endpoint. -/
def advance (ss : List Row) : ℕ → ℤ → ℤ → Bool
  | 0, x, stop => decide (stop≤x)
  | n+1, x, stop =>
    if stop≤x then true else
    let z := reach x ss
    if x<z then advance ss n z stop else false

theorem advance_sound {W P ss} (h : ∀ s∈ss, SoundRow W P s) (fuel) {x stop}
    (hc : advance ss fuel x stop=true) : Good W P x stop := by
  induction fuel generalizing x with
  | zero => exact good_empty (by simpa [advance] using hc)
  | succ n ih =>
    by_cases he : stop≤x
    · exact good_empty he
    simp only [advance,he,if_false] at hc
    split at hc
    next =>
      intro y hxy hys j
      by_cases hfront : y<(reach x ss:ℝ)
      · exact reach_good h y hxy hfront j
      · exact ih hc y (le_of_not_gt hfront) hys j
    next => contradiction

def bankCheck (fuel lo hi p u v a b : ℕ) : Bool :=
  advance (bankRows lo hi p u v a b) fuel 0 (2*(master p u v a b:ℤ))

theorem bankCheck_sound {fuel lo hi p u v a b : ℕ} (hp : p.Prime)
    (h : bankCheck fuel lo hi p u v a b=true) :
    ∀ x : ℝ, BankArc lo hi (master p u v a b) x := by
  have hsound := advance_sound (fun s hs => bankRows_sound hp hs) fuel h
  have hpos : 0 < 2*(master p u v a b:ℤ) := by
    have := hp.pos; unfold master; positivity
  exact all_real hpos hsound

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

open Sweep

/-- A translated half-open gap between certified endpoints. -/
def InGaps (P : ℤ) (holes : List Hole) (x : ℝ) : Prop :=
  ∃ z ∈ holes, ∃ j : ℤ, ((z.1+P*j:ℤ):ℝ) ≤ x ∧ x < ((z.2+P*j:ℤ):ℝ)

private theorem scan_or_gap {W P ss n holes} (hp : 0 < P)
    (hs : ∀ s∈ss, SoundRow W P s) (hscan : scan ss n 0 P=some holes) :
    ∀ x : ℝ, W x ∨ InGaps P holes x := by
  refine all_real (W:=fun x => W x ∨ InGaps P holes x) hp ?_
  refine scan_good (ss:=ss) ?_ n hscan ?_
  · intro s hrow j x hl hr k
    exact Or.inl (hs s hrow j x hl hr k)
  · intro z hz x hl hr k
    exact Or.inr ⟨z,hz,k,by push_cast; linarith,by push_cast; linarith⟩

/-- The least integer multiple of P putting a phase strictly beyond the left endpoint. -/
def apart (P delta : ℤ) (z w : Hole) : Bool :=
  decide (w.2-z.1 ≤ delta+P*((w.1-z.2-delta)/P+1))

theorem apart_sound {P delta : ℤ} {holes : List Hole} (hp : 0 < P)
    (hs : holes.all (fun u => holes.all (apart P delta u))=true) {x : ℝ}
    (hx : InGaps P holes x) : ¬InGaps P holes (x+(delta:ℝ)) := by
  obtain ⟨u,hu,j,hl,hr⟩ := hx
  rintro ⟨v,hv,k,hl',hr'⟩
  have hgood := List.all_eq_true.mp (List.all_eq_true.mp hs u hu) v hv
  simp only [apart,decide_eq_true_eq] at hgood
  have hleftReal : ((v.1-u.2:ℤ):ℝ) < ((delta+P*(j-k):ℤ):ℝ) := by
    push_cast at hr hl' ⊢
    linarith
  have hrightReal : ((delta+P*(j-k):ℤ):ℝ) < ((v.2-u.1:ℤ):ℝ) := by
    push_cast at hl hr' ⊢
    linarith
  have hleft : v.1-u.2 < delta+P*(j-k) := by exact_mod_cast hleftReal
  have hright : delta+P*(j-k) < v.2-u.1 := by exact_mod_cast hrightReal
  have ht : (v.1-u.2-delta)/P < j-k := (Int.ediv_lt_iff_lt_mul hp).2 (by
    rw [mul_comm (j-k) P]; omega)
  have hscale := mul_le_mul_of_nonneg_left (by omega :
    (v.1-u.2-delta)/P+1 ≤ j-k) hp.le
  omega

/-- Certify every normalized master phase using one of two specified translates. -/
theorem paired_of_scan {W P ss n holes delta} (hp : 0 < P) (hs : ∀ s∈ss, SoundRow W P s)
    (hscan : scan ss n 0 P=some holes)
    (hsep : holes.all (fun u => holes.all (apart P delta u))=true) :
    ∀ x : ℝ, W x ∨ W (x+(delta:ℝ)) := by
  intro x
  have hh := scan_or_gap hp hs hscan
  rcases hh x with h|h
  · exact Or.inl h
  rcases hh (x+(delta:ℝ)) with h'|h'
  · exact Or.inr h'
  exact False.elim (apart_sound hp hsep h h')

def bankGaps (fuel lo hi p u v a b : ℕ) : Option (List Hole) :=
  scan (bankRows lo hi p u v a b) fuel 0 (2*(master p u v a b:ℤ))

def pairCheck (fuel lo hi p u v a b : ℕ) (delta : ℤ) : Bool :=
  match bankGaps fuel lo hi p u v a b with
  | none => false
  | some holes =>
    holes.all fun x => holes.all (apart (2*(master p u v a b:ℤ)) delta x)

/-- The scan equality can be shared between every phase of this bank. -/
theorem paired_from_gaps {fuel lo hi p u v a b : ℕ} {delta : ℤ} {holes}
    (hp : p.Prime) (hscan : bankGaps fuel lo hi p u v a b=some holes)
    (hsep : holes.all (fun x => holes.all (apart (2*(master p u v a b:ℤ)) delta x))=true) :
    ∀ x : ℝ, BankArc lo hi (master p u v a b) x ∨
      BankArc lo hi (master p u v a b) (x+(delta:ℝ)) := by
  have hpos : 0 < 2*(master p u v a b:ℤ) := by have := hp.pos; unfold master; positivity
  exact paired_of_scan hpos (fun s hs => bankRows_sound hp hs) hscan hsep

theorem pairCheck_sound {fuel lo hi p u v a b : ℕ} {delta : ℤ}
    (hp : p.Prime) (hc : pairCheck fuel lo hi p u v a b delta=true) :
    ∀ x : ℝ, BankArc lo hi (master p u v a b) x ∨
      BankArc lo hi (master p u v a b) (x+(delta:ℝ)) := by
  cases hs : bankGaps fuel lo hi p u v a b with
  | none => simp [pairCheck,hs] at hc
  | some holes => exact paired_from_gaps hp hs (by simpa only [pairCheck,hs] using hc)

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

open Sweep

def phaseDelta (p core inv r : ℕ) : ℤ := ((core*(r*inv%p):ℕ):ℤ)

def assigned (p core inv mask : ℕ) (P : ℤ) (holes : List Hole) : Bool :=
  (List.range p).all fun r =>
    (!mask.testBit r) || holes.all (fun x => holes.all (apart P (phaseDelta p core inv r) x))

def corePeriod (u v a b : ℕ) := 2*(2^(u+a)*5^(v+b))

def maskCheck (fuel lo hi p u v a b inv mask : ℕ) : Bool :=
  match bankGaps fuel lo hi p u v a b with
  | none => false
  | some holes => assigned p (corePeriod u v a b) inv mask (2*(master p u v a b:ℤ)) holes

theorem paired_from_mask {fuel lo hi p u v a b inv mask : ℕ} {holes : List Hole}
    (hp : p.Prime) (hg : bankGaps fuel lo hi p u v a b=some holes)
    (ht : assigned p (corePeriod u v a b) inv mask (2*(master p u v a b:ℤ)) holes = true)
    {r : ℕ} (hr : r<p) (hm : mask.testBit r = true) :
    ∀ x : ℝ, BankArc lo hi (master p u v a b) x ∨
      BankArc lo hi (master p u v a b) (x+(phaseDelta p (corePeriod u v a b) inv r:ℤ)) := by
  have hout := List.all_eq_true.mp ht r (List.mem_range.mpr hr)
  apply paired_from_gaps hp hg
  simpa only [hm,Bool.not_true,Bool.false_or] using hout

theorem maskCheck_sound {fuel lo hi p u v a b inv mask : ℕ}
    (hp : p.Prime) (ht : maskCheck fuel lo hi p u v a b inv mask = true)
    {r : ℕ} (hr : r<p) (hm : mask.testBit r = true) :
    ∀ x : ℝ, BankArc lo hi (master p u v a b) x ∨
      BankArc lo hi (master p u v a b) (x+(phaseDelta p (corePeriod u v a b) inv r:ℤ)) := by
  cases hg : bankGaps fuel lo hi p u v a b with
  | none => simp [maskCheck,hg] at ht
  | some holes => exact paired_from_mask hp hg (by simpa only [maskCheck,hg] using ht) hr hm

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

structure PhaseBank where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  fuel : ℕ
  inv : ℕ
  mask : ℕ
deriving Repr

def accepts (p r : ℕ) (s : PhaseBank) : Bool :=
  let L := corePeriod s.u s.v s.a s.b
  let j := r*s.inv % p
  s.mask.testBit r && decide ((p:ℤ) ∣ 5*(L:ℤ)*(j:ℤ)-(r:ℤ))

def sevenCheck (lo hi p : ℕ) (ss : List PhaseBank) : Bool :=
  ss.all (fun s => maskCheck s.fuel lo hi p s.u s.v s.a s.b s.inv s.mask) &&
    (List.range p).all (fun r => r==0 || ss.any (accepts p r))

theorem sevenCheck_sound {lo hi p : ℕ} {ss : List PhaseBank} (hp : p.Prime)
    (h : sevenCheck lo hi p ss=true) :
    ∀ r : ℕ, 0 < r → r < p → ∃ A F j : ℕ,
      ((p:ℤ) ∣ 5*((2*(2^A*5^F):ℕ):ℤ)*(j:ℤ)-(r:ℤ)) ∧
      ∀ x : ℝ, BankArc lo hi (2^A*5^F*p) x ∨
        BankArc lo hi (2^A*5^F*p) (x+((2*(2^A*5^F)*j:ℕ):ℝ)) := by
  unfold sevenCheck at h
  obtain ⟨hall,hrange⟩ := Bool.and_eq_true_iff.mp h
  intro r hpos hr
  have hh := List.all_eq_true.mp hrange r (List.mem_range.mpr hr)
  have hs : ss.any (accepts p r) = true := by
    simpa [Nat.ne_of_gt hpos] using hh
  obtain ⟨s,hsmem,ha⟩ := List.any_eq_true.mp hs
  unfold accepts at ha
  dsimp only at ha
  have ha' := Bool.and_eq_true_iff.mp ha
  have hg := List.all_eq_true.mp hall s hsmem
  have hpair := maskCheck_sound hp hg hr ha'.1
  refine ⟨s.u+s.a,s.v+s.b,r*s.inv%p,of_decide_eq_true ha'.2,?_⟩
  simpa only [phaseDelta,corePeriod,master,Int.cast_natCast] using hpair

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_00 : List PhaseBank := [⟨3,1,6,2,69,4,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_00 : sevenCheck 62500 64500 41 banks41_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_01 : List PhaseBank := [⟨3,2,4,2,83,36,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_01 : sevenCheck 64500 68500 41 banks41_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_02 : List PhaseBank := [⟨3,2,4,2,71,36,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_02 : sevenCheck 68500 76500 41 banks41_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_03 : List PhaseBank := [⟨3,2,4,2,63,36,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_03 : sevenCheck 76500 78500 41 banks41_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_04 : List PhaseBank := [⟨3,2,4,2,77,36,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_04 : sevenCheck 78500 80500 41 banks41_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_05 : List PhaseBank := [⟨2,1,7,3,227,9,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_05 : sevenCheck 80500 88500 41 banks41_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_06 : List PhaseBank := [⟨8,0,4,2,71,23,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_06 : sevenCheck 88500 90500 41 banks41_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_07 : List PhaseBank := [⟨8,0,4,2,69,23,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_07 : sevenCheck 90500 98500 41 banks41_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_08 : List PhaseBank := [⟨2,1,7,3,185,9,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_08 : sevenCheck 98500 102500 41 banks41_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_09 : List PhaseBank := [⟨6,1,4,2,83,2,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_09 : sevenCheck 102500 106500 41 banks41_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_10 : List PhaseBank := [⟨6,1,4,2,73,2,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_10 : sevenCheck 106500 114500 41 banks41_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks41_11 : List PhaseBank := [⟨6,1,4,2,69,2,0x1fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked41_11 : sevenCheck 114500 125000 41 banks41_11 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_00 : List PhaseBank := [⟨3,1,6,2,61,25,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_00 : sevenCheck 62500 63000 43 banks43_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_01 : List PhaseBank := [⟨5,0,6,2,61,42,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_01 : sevenCheck 63000 65000 43 banks43_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_02 : List PhaseBank := [⟨3,1,6,2,71,25,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_02 : sevenCheck 65000 69000 43 banks43_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_03 : List PhaseBank := [⟨3,1,6,2,61,25,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_03 : sevenCheck 69000 77000 43 banks43_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_04 : List PhaseBank := [⟨3,1,6,2,63,25,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_04 : sevenCheck 77000 85000 43 banks43_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_05 : List PhaseBank := [⟨6,0,6,2,77,21,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_05 : sevenCheck 85000 89000 43 banks43_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_06 : List PhaseBank := [⟨6,0,6,2,67,21,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_06 : sevenCheck 89000 91000 43 banks43_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_07 : List PhaseBank := [⟨6,0,6,2,67,21,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_07 : sevenCheck 91000 99000 43 banks43_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_08 : List PhaseBank := [⟨6,0,6,2,75,21,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_08 : sevenCheck 99000 103000 43 banks43_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_09 : List PhaseBank := [⟨6,0,6,2,81,21,0x7fffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_09 : sevenCheck 103000 111000 43 banks43_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks43_10 : List PhaseBank := [⟨4,1,4,2,21,7,0x6ffb696dff6⟩,⟨6,0,6,2,63,21,0x10049692008⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked43_10 : sevenCheck 111000 125000 43 banks43_10 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_00 : List PhaseBank := [⟨5,0,7,3,493,6,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_00 : sevenCheck 62500 63000 47 banks47_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_01 : List PhaseBank := [⟨5,0,7,3,519,6,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_01 : sevenCheck 63000 67000 47 banks47_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_02 : List PhaseBank := [⟨3,1,6,2,79,1,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_02 : sevenCheck 67000 75000 47 banks47_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_03 : List PhaseBank := [⟨3,1,4,2,25,4,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_03 : sevenCheck 75000 75500 47 banks47_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_04 : List PhaseBank := [⟨3,1,4,2,19,4,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_04 : sevenCheck 75500 76000 47 banks47_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_05 : List PhaseBank := [⟨6,0,6,2,93,30,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_05 : sevenCheck 76000 84000 47 banks47_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_06 : List PhaseBank := [⟨2,2,6,2,137,38,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_06 : sevenCheck 84000 92000 47 banks47_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_07 : List PhaseBank := [⟨3,1,6,2,63,1,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_07 : sevenCheck 92000 94000 47 banks47_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_08 : List PhaseBank := [⟨2,2,6,2,131,38,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_08 : sevenCheck 94000 94500 47 banks47_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_09 : List PhaseBank := [⟨3,1,6,2,53,1,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_09 : sevenCheck 94500 95000 47 banks47_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_10 : List PhaseBank := [⟨4,1,6,2,93,24,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_10 : sevenCheck 95000 111000 47 banks47_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_11 : List PhaseBank := [⟨6,0,6,2,75,30,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_11 : sevenCheck 111000 119000 47 banks47_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks47_12 : List PhaseBank := [⟨2,2,6,2,97,38,0x7ffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked47_12 : sevenCheck 119000 125000 47 banks47_12 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_00 : List PhaseBank := [⟨3,1,6,2,95,17,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_00 : sevenCheck 62500 64500 53 banks53_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_01 : List PhaseBank := [⟨3,1,6,2,83,17,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_01 : sevenCheck 64500 66500 53 banks53_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_02 : List PhaseBank := [⟨3,1,6,2,93,17,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_02 : sevenCheck 66500 68500 53 banks53_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_03 : List PhaseBank := [⟨5,0,6,2,71,8,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_03 : sevenCheck 68500 72500 53 banks53_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_04 : List PhaseBank := [⟨5,0,6,2,67,8,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_04 : sevenCheck 72500 80500 53 banks53_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_05 : List PhaseBank := [⟨2,2,4,2,43,6,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_05 : sevenCheck 80500 84500 53 banks53_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_06 : List PhaseBank := [⟨3,1,4,2,25,15,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_06 : sevenCheck 84500 85500 53 banks53_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_07 : List PhaseBank := [⟨3,1,4,2,19,15,0x1fbdfbf3f7ef7e⟩,⟨5,0,6,2,61,8,0x42040c081080⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_07 : sevenCheck 85500 93500 53 banks53_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_08 : List PhaseBank := [⟨5,0,6,2,57,8,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_08 : sevenCheck 93500 94500 53 banks53_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_09 : List PhaseBank := [⟨3,1,6,2,61,17,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_09 : sevenCheck 94500 98500 53 banks53_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_10 : List PhaseBank := [⟨4,1,6,2,107,35,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_10 : sevenCheck 98500 106500 53 banks53_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_11 : List PhaseBank := [⟨4,1,6,2,93,35,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_11 : sevenCheck 106500 114500 53 banks53_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks53_12 : List PhaseBank := [⟨4,1,6,2,87,35,0x1ffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked53_12 : sevenCheck 114500 125000 53 banks53_12 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_00 : List PhaseBank := [⟨3,1,7,3,813,33,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_00 : sevenCheck 62500 70500 59 banks59_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_01 : List PhaseBank := [⟨3,1,7,3,703,33,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_01 : sevenCheck 70500 74500 59 banks59_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_02 : List PhaseBank := [⟨3,1,7,3,669,33,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_02 : sevenCheck 74500 76500 59 banks59_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_03 : List PhaseBank := [⟨3,1,7,3,659,33,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_03 : sevenCheck 76500 80500 59 banks59_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_04 : List PhaseBank := [⟨3,1,7,3,633,33,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_04 : sevenCheck 80500 84500 59 banks59_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_05 : List PhaseBank := [⟨6,0,6,2,103,44,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_05 : sevenCheck 84500 86500 59 banks59_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_06 : List PhaseBank := [⟨6,0,6,2,105,44,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_06 : sevenCheck 86500 90500 59 banks59_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_07 : List PhaseBank := [⟨6,0,6,2,101,44,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_07 : sevenCheck 90500 92500 59 banks59_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_08 : List PhaseBank := [⟨6,0,6,2,95,44,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_08 : sevenCheck 92500 93000 59 banks59_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_09 : List PhaseBank := [⟨2,2,6,2,153,14,0x7fffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_09 : sevenCheck 93000 95000 59 banks59_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_10 : List PhaseBank := [⟨2,2,4,2,45,56,0x318fffffffff18c⟩,⟨6,0,6,2,121,44,0x4e7000000000e72⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_10 : sevenCheck 95000 111000 59 banks59_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks59_11 : List PhaseBank := [⟨5,0,7,3,387,56,0x7ffffff9ffffffe⟩,⟨2,2,6,2,135,14,0x60000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked59_11 : sevenCheck 111000 125000 59 banks59_11 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_00 : List PhaseBank := [⟨3,1,6,2,89,5,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_00 : sevenCheck 62500 63000 61 banks61_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_01 : List PhaseBank := [⟨3,1,6,2,103,5,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_01 : sevenCheck 63000 67000 61 banks61_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_02 : List PhaseBank := [⟨3,1,6,2,99,5,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_02 : sevenCheck 67000 68000 61 banks61_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_03 : List PhaseBank := [⟨2,2,6,2,213,2,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_03 : sevenCheck 68000 72000 61 banks61_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_04 : List PhaseBank := [⟨5,0,6,2,77,52,0x1ff7fffffffffbfe⟩,⟨3,1,6,2,97,5,0x8000000000400⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_04 : sevenCheck 72000 76000 61 banks61_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_05 : List PhaseBank := [⟨2,2,4,2,53,8,0x1bfb36fedfdb37f6⟩,⟨6,0,6,2,123,26,0x404c9012024c808⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_05 : sevenCheck 76000 84000 61 banks61_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_06 : List PhaseBank := [⟨6,0,6,2,109,26,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_06 : sevenCheck 84000 92000 61 banks61_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_07 : List PhaseBank := [⟨5,0,6,2,61,52,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_07 : sevenCheck 92000 93000 61 banks61_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_08 : List PhaseBank := [⟨6,0,6,2,99,26,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_08 : sevenCheck 93000 101000 61 banks61_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_09 : List PhaseBank := [⟨6,0,6,2,99,26,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_09 : sevenCheck 101000 105000 61 banks61_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_10 : List PhaseBank := [⟨6,0,6,2,99,26,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_10 : sevenCheck 105000 109000 61 banks61_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_11 : List PhaseBank := [⟨3,1,6,2,63,5,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_11 : sevenCheck 109000 117000 61 banks61_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks61_12 : List PhaseBank := [⟨3,1,7,3,451,31,0x1ffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked61_12 : sevenCheck 117000 125000 61 banks61_12 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_00 : List PhaseBank := [⟨3,1,6,2,113,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_00 : sevenCheck 62500 64500 67 banks67_00 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_01 : List PhaseBank := [⟨3,1,6,2,105,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_01 : sevenCheck 64500 65500 67 banks67_01 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_02 : List PhaseBank := [⟨3,1,6,2,111,21,0x7fbfffffffffffdfe⟩,⟨6,0,6,2,169,55,0x400000000000200⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_02 : sevenCheck 65500 67500 67 banks67_02 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_03 : List PhaseBank := [⟨3,1,6,2,113,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_03 : sevenCheck 67500 68500 67 banks67_03 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_04 : List PhaseBank := [⟨3,1,6,2,105,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_04 : sevenCheck 68500 70500 67 banks67_04 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_05 : List PhaseBank := [⟨3,1,6,2,111,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_05 : sevenCheck 70500 71500 67 banks67_05 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_06 : List PhaseBank := [⟨3,1,6,2,105,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_06 : sevenCheck 71500 73500 67 banks67_06 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_07 : List PhaseBank := [⟨3,1,6,2,113,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_07 : sevenCheck 73500 74500 67 banks67_07 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_08 : List PhaseBank := [⟨6,0,6,2,139,55,0x7dfefbfffffdf7fbe⟩,⟨2,2,4,2,85,47,0x2010400000208040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_08 : sevenCheck 74500 78500 67 banks67_08 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_09 : List PhaseBank := [⟨3,1,6,2,111,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_09 : sevenCheck 78500 79500 67 banks67_09 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_10 : List PhaseBank := [⟨3,1,6,2,117,21,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_10 : sevenCheck 79500 80500 67 banks67_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_11 : List PhaseBank := [⟨4,1,4,2,47,42,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_11 : sevenCheck 80500 81500 67 banks67_11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_12 : List PhaseBank := [⟨4,1,4,2,49,42,0x7dfffffffffffffbe⟩,⟨2,2,4,2,85,47,0x2000000000000040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_12 : sevenCheck 81500 83500 67 banks67_12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_13 : List PhaseBank := [⟨4,1,4,2,41,42,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_13 : sevenCheck 83500 84500 67 banks67_13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_14 : List PhaseBank := [⟨6,0,6,2,125,55,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_14 : sevenCheck 84500 88500 67 banks67_14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_15 : List PhaseBank := [⟨6,0,6,2,113,55,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_15 : sevenCheck 88500 96500 67 banks67_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_16 : List PhaseBank := [⟨6,0,6,2,123,55,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_16 : sevenCheck 96500 104500 67 banks67_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_17 : List PhaseBank := [⟨4,1,6,2,125,44,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_17 : sevenCheck 104500 112500 67 banks67_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def banks67_18 : List PhaseBank := [⟨4,1,6,2,111,44,0x7fffffffffffffffe⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked67_18 : sevenCheck 112500 125000 67 banks67_18 = true := by decide +kernel

end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal.SevenBatch

private theorem range41_00 : PairedRange 41 62500 64500 :=
  PairedRange.of_band (p:=41) (lo:=62500) (hi:=64500) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=64500) (ss:=banks41_00)
      (by decide : Nat.Prime 41) checked41_00)

private theorem range41_01 : PairedRange 41 64500 68500 :=
  PairedRange.of_band (p:=41) (lo:=64500) (hi:=68500) (by decide)
    (sevenCheck_sound (lo:=64500) (hi:=68500) (ss:=banks41_01)
      (by decide : Nat.Prime 41) checked41_01)

private theorem range41_02 : PairedRange 41 68500 76500 :=
  PairedRange.of_band (p:=41) (lo:=68500) (hi:=76500) (by decide)
    (sevenCheck_sound (lo:=68500) (hi:=76500) (ss:=banks41_02)
      (by decide : Nat.Prime 41) checked41_02)

private theorem range41_03 : PairedRange 41 76500 78500 :=
  PairedRange.of_band (p:=41) (lo:=76500) (hi:=78500) (by decide)
    (sevenCheck_sound (lo:=76500) (hi:=78500) (ss:=banks41_03)
      (by decide : Nat.Prime 41) checked41_03)

private theorem range41_04 : PairedRange 41 78500 80500 :=
  PairedRange.of_band (p:=41) (lo:=78500) (hi:=80500) (by decide)
    (sevenCheck_sound (lo:=78500) (hi:=80500) (ss:=banks41_04)
      (by decide : Nat.Prime 41) checked41_04)

private theorem range41_05 : PairedRange 41 80500 88500 :=
  PairedRange.of_band (p:=41) (lo:=80500) (hi:=88500) (by decide)
    (sevenCheck_sound (lo:=80500) (hi:=88500) (ss:=banks41_05)
      (by decide : Nat.Prime 41) checked41_05)

private theorem range41_06 : PairedRange 41 88500 90500 :=
  PairedRange.of_band (p:=41) (lo:=88500) (hi:=90500) (by decide)
    (sevenCheck_sound (lo:=88500) (hi:=90500) (ss:=banks41_06)
      (by decide : Nat.Prime 41) checked41_06)

private theorem range41_07 : PairedRange 41 90500 98500 :=
  PairedRange.of_band (p:=41) (lo:=90500) (hi:=98500) (by decide)
    (sevenCheck_sound (lo:=90500) (hi:=98500) (ss:=banks41_07)
      (by decide : Nat.Prime 41) checked41_07)

private theorem range41_08 : PairedRange 41 98500 102500 :=
  PairedRange.of_band (p:=41) (lo:=98500) (hi:=102500) (by decide)
    (sevenCheck_sound (lo:=98500) (hi:=102500) (ss:=banks41_08)
      (by decide : Nat.Prime 41) checked41_08)

private theorem range41_09 : PairedRange 41 102500 106500 :=
  PairedRange.of_band (p:=41) (lo:=102500) (hi:=106500) (by decide)
    (sevenCheck_sound (lo:=102500) (hi:=106500) (ss:=banks41_09)
      (by decide : Nat.Prime 41) checked41_09)

private theorem range41_10 : PairedRange 41 106500 114500 :=
  PairedRange.of_band (p:=41) (lo:=106500) (hi:=114500) (by decide)
    (sevenCheck_sound (lo:=106500) (hi:=114500) (ss:=banks41_10)
      (by decide : Nat.Prime 41) checked41_10)

private theorem range41_11 : PairedRange 41 114500 125000 :=
  PairedRange.of_band (p:=41) (lo:=114500) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=114500) (hi:=125000) (ss:=banks41_11)
      (by decide : Nat.Prime 41) checked41_11)

theorem full41 : PairedRange 41 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range41_00 range41_01) range41_02) range41_03) range41_04) range41_05) range41_06) range41_07) range41_08) range41_09) range41_10) range41_11)

theorem two41 {n : ℕ} {w : ℤ} (sq : (41:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(41:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full41 ⟨37,(-9),by decide⟩ sq hnz hn


private theorem range43_00 : PairedRange 43 62500 63000 :=
  PairedRange.of_band (p:=43) (lo:=62500) (hi:=63000) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=63000) (ss:=banks43_00)
      (by decide : Nat.Prime 43) checked43_00)

private theorem range43_01 : PairedRange 43 63000 65000 :=
  PairedRange.of_band (p:=43) (lo:=63000) (hi:=65000) (by decide)
    (sevenCheck_sound (lo:=63000) (hi:=65000) (ss:=banks43_01)
      (by decide : Nat.Prime 43) checked43_01)

private theorem range43_02 : PairedRange 43 65000 69000 :=
  PairedRange.of_band (p:=43) (lo:=65000) (hi:=69000) (by decide)
    (sevenCheck_sound (lo:=65000) (hi:=69000) (ss:=banks43_02)
      (by decide : Nat.Prime 43) checked43_02)

private theorem range43_03 : PairedRange 43 69000 77000 :=
  PairedRange.of_band (p:=43) (lo:=69000) (hi:=77000) (by decide)
    (sevenCheck_sound (lo:=69000) (hi:=77000) (ss:=banks43_03)
      (by decide : Nat.Prime 43) checked43_03)

private theorem range43_04 : PairedRange 43 77000 85000 :=
  PairedRange.of_band (p:=43) (lo:=77000) (hi:=85000) (by decide)
    (sevenCheck_sound (lo:=77000) (hi:=85000) (ss:=banks43_04)
      (by decide : Nat.Prime 43) checked43_04)

private theorem range43_05 : PairedRange 43 85000 89000 :=
  PairedRange.of_band (p:=43) (lo:=85000) (hi:=89000) (by decide)
    (sevenCheck_sound (lo:=85000) (hi:=89000) (ss:=banks43_05)
      (by decide : Nat.Prime 43) checked43_05)

private theorem range43_06 : PairedRange 43 89000 91000 :=
  PairedRange.of_band (p:=43) (lo:=89000) (hi:=91000) (by decide)
    (sevenCheck_sound (lo:=89000) (hi:=91000) (ss:=banks43_06)
      (by decide : Nat.Prime 43) checked43_06)

private theorem range43_07 : PairedRange 43 91000 99000 :=
  PairedRange.of_band (p:=43) (lo:=91000) (hi:=99000) (by decide)
    (sevenCheck_sound (lo:=91000) (hi:=99000) (ss:=banks43_07)
      (by decide : Nat.Prime 43) checked43_07)

private theorem range43_08 : PairedRange 43 99000 103000 :=
  PairedRange.of_band (p:=43) (lo:=99000) (hi:=103000) (by decide)
    (sevenCheck_sound (lo:=99000) (hi:=103000) (ss:=banks43_08)
      (by decide : Nat.Prime 43) checked43_08)

private theorem range43_09 : PairedRange 43 103000 111000 :=
  PairedRange.of_band (p:=43) (lo:=103000) (hi:=111000) (by decide)
    (sevenCheck_sound (lo:=103000) (hi:=111000) (ss:=banks43_09)
      (by decide : Nat.Prime 43) checked43_09)

private theorem range43_10 : PairedRange 43 111000 125000 :=
  PairedRange.of_band (p:=43) (lo:=111000) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=111000) (hi:=125000) (ss:=banks43_10)
      (by decide : Nat.Prime 43) checked43_10)

theorem full43 : PairedRange 43 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range43_00 range43_01) range43_02) range43_03) range43_04) range43_05) range43_06) range43_07) range43_08) range43_09) range43_10)

theorem two43 {n : ℕ} {w : ℤ} (sq : (43:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(43:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full43 ⟨13,(-3),by decide⟩ sq hnz hn


private theorem range47_00 : PairedRange 47 62500 63000 :=
  PairedRange.of_band (p:=47) (lo:=62500) (hi:=63000) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=63000) (ss:=banks47_00)
      (by decide : Nat.Prime 47) checked47_00)

private theorem range47_01 : PairedRange 47 63000 67000 :=
  PairedRange.of_band (p:=47) (lo:=63000) (hi:=67000) (by decide)
    (sevenCheck_sound (lo:=63000) (hi:=67000) (ss:=banks47_01)
      (by decide : Nat.Prime 47) checked47_01)

private theorem range47_02 : PairedRange 47 67000 75000 :=
  PairedRange.of_band (p:=47) (lo:=67000) (hi:=75000) (by decide)
    (sevenCheck_sound (lo:=67000) (hi:=75000) (ss:=banks47_02)
      (by decide : Nat.Prime 47) checked47_02)

private theorem range47_03 : PairedRange 47 75000 75500 :=
  PairedRange.of_band (p:=47) (lo:=75000) (hi:=75500) (by decide)
    (sevenCheck_sound (lo:=75000) (hi:=75500) (ss:=banks47_03)
      (by decide : Nat.Prime 47) checked47_03)

private theorem range47_04 : PairedRange 47 75500 76000 :=
  PairedRange.of_band (p:=47) (lo:=75500) (hi:=76000) (by decide)
    (sevenCheck_sound (lo:=75500) (hi:=76000) (ss:=banks47_04)
      (by decide : Nat.Prime 47) checked47_04)

private theorem range47_05 : PairedRange 47 76000 84000 :=
  PairedRange.of_band (p:=47) (lo:=76000) (hi:=84000) (by decide)
    (sevenCheck_sound (lo:=76000) (hi:=84000) (ss:=banks47_05)
      (by decide : Nat.Prime 47) checked47_05)

private theorem range47_06 : PairedRange 47 84000 92000 :=
  PairedRange.of_band (p:=47) (lo:=84000) (hi:=92000) (by decide)
    (sevenCheck_sound (lo:=84000) (hi:=92000) (ss:=banks47_06)
      (by decide : Nat.Prime 47) checked47_06)

private theorem range47_07 : PairedRange 47 92000 94000 :=
  PairedRange.of_band (p:=47) (lo:=92000) (hi:=94000) (by decide)
    (sevenCheck_sound (lo:=92000) (hi:=94000) (ss:=banks47_07)
      (by decide : Nat.Prime 47) checked47_07)

private theorem range47_08 : PairedRange 47 94000 94500 :=
  PairedRange.of_band (p:=47) (lo:=94000) (hi:=94500) (by decide)
    (sevenCheck_sound (lo:=94000) (hi:=94500) (ss:=banks47_08)
      (by decide : Nat.Prime 47) checked47_08)

private theorem range47_09 : PairedRange 47 94500 95000 :=
  PairedRange.of_band (p:=47) (lo:=94500) (hi:=95000) (by decide)
    (sevenCheck_sound (lo:=94500) (hi:=95000) (ss:=banks47_09)
      (by decide : Nat.Prime 47) checked47_09)

private theorem range47_10 : PairedRange 47 95000 111000 :=
  PairedRange.of_band (p:=47) (lo:=95000) (hi:=111000) (by decide)
    (sevenCheck_sound (lo:=95000) (hi:=111000) (ss:=banks47_10)
      (by decide : Nat.Prime 47) checked47_10)

private theorem range47_11 : PairedRange 47 111000 119000 :=
  PairedRange.of_band (p:=47) (lo:=111000) (hi:=119000) (by decide)
    (sevenCheck_sound (lo:=111000) (hi:=119000) (ss:=banks47_11)
      (by decide : Nat.Prime 47) checked47_11)

private theorem range47_12 : PairedRange 47 119000 125000 :=
  PairedRange.of_band (p:=47) (lo:=119000) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=119000) (hi:=125000) (ss:=banks47_12)
      (by decide : Nat.Prime 47) checked47_12)

theorem full47 : PairedRange 47 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range47_00 range47_01) range47_02) range47_03) range47_04) range47_05) range47_06) range47_07) range47_08) range47_09) range47_10) range47_11) range47_12)

theorem two47 {n : ℕ} {w : ℤ} (sq : (47:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(47:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full47 ⟨33,(-7),by decide⟩ sq hnz hn


private theorem range53_00 : PairedRange 53 62500 64500 :=
  PairedRange.of_band (p:=53) (lo:=62500) (hi:=64500) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=64500) (ss:=banks53_00)
      (by decide : Nat.Prime 53) checked53_00)

private theorem range53_01 : PairedRange 53 64500 66500 :=
  PairedRange.of_band (p:=53) (lo:=64500) (hi:=66500) (by decide)
    (sevenCheck_sound (lo:=64500) (hi:=66500) (ss:=banks53_01)
      (by decide : Nat.Prime 53) checked53_01)

private theorem range53_02 : PairedRange 53 66500 68500 :=
  PairedRange.of_band (p:=53) (lo:=66500) (hi:=68500) (by decide)
    (sevenCheck_sound (lo:=66500) (hi:=68500) (ss:=banks53_02)
      (by decide : Nat.Prime 53) checked53_02)

private theorem range53_03 : PairedRange 53 68500 72500 :=
  PairedRange.of_band (p:=53) (lo:=68500) (hi:=72500) (by decide)
    (sevenCheck_sound (lo:=68500) (hi:=72500) (ss:=banks53_03)
      (by decide : Nat.Prime 53) checked53_03)

private theorem range53_04 : PairedRange 53 72500 80500 :=
  PairedRange.of_band (p:=53) (lo:=72500) (hi:=80500) (by decide)
    (sevenCheck_sound (lo:=72500) (hi:=80500) (ss:=banks53_04)
      (by decide : Nat.Prime 53) checked53_04)

private theorem range53_05 : PairedRange 53 80500 84500 :=
  PairedRange.of_band (p:=53) (lo:=80500) (hi:=84500) (by decide)
    (sevenCheck_sound (lo:=80500) (hi:=84500) (ss:=banks53_05)
      (by decide : Nat.Prime 53) checked53_05)

private theorem range53_06 : PairedRange 53 84500 85500 :=
  PairedRange.of_band (p:=53) (lo:=84500) (hi:=85500) (by decide)
    (sevenCheck_sound (lo:=84500) (hi:=85500) (ss:=banks53_06)
      (by decide : Nat.Prime 53) checked53_06)

private theorem range53_07 : PairedRange 53 85500 93500 :=
  PairedRange.of_band (p:=53) (lo:=85500) (hi:=93500) (by decide)
    (sevenCheck_sound (lo:=85500) (hi:=93500) (ss:=banks53_07)
      (by decide : Nat.Prime 53) checked53_07)

private theorem range53_08 : PairedRange 53 93500 94500 :=
  PairedRange.of_band (p:=53) (lo:=93500) (hi:=94500) (by decide)
    (sevenCheck_sound (lo:=93500) (hi:=94500) (ss:=banks53_08)
      (by decide : Nat.Prime 53) checked53_08)

private theorem range53_09 : PairedRange 53 94500 98500 :=
  PairedRange.of_band (p:=53) (lo:=94500) (hi:=98500) (by decide)
    (sevenCheck_sound (lo:=94500) (hi:=98500) (ss:=banks53_09)
      (by decide : Nat.Prime 53) checked53_09)

private theorem range53_10 : PairedRange 53 98500 106500 :=
  PairedRange.of_band (p:=53) (lo:=98500) (hi:=106500) (by decide)
    (sevenCheck_sound (lo:=98500) (hi:=106500) (ss:=banks53_10)
      (by decide : Nat.Prime 53) checked53_10)

private theorem range53_11 : PairedRange 53 106500 114500 :=
  PairedRange.of_band (p:=53) (lo:=106500) (hi:=114500) (by decide)
    (sevenCheck_sound (lo:=106500) (hi:=114500) (ss:=banks53_11)
      (by decide : Nat.Prime 53) checked53_11)

private theorem range53_12 : PairedRange 53 114500 125000 :=
  PairedRange.of_band (p:=53) (lo:=114500) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=114500) (hi:=125000) (ss:=banks53_12)
      (by decide : Nat.Prime 53) checked53_12)

theorem full53 : PairedRange 53 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range53_00 range53_01) range53_02) range53_03) range53_04) range53_05) range53_06) range53_07) range53_08) range53_09) range53_10) range53_11) range53_12)

theorem two53 {n : ℕ} {w : ℤ} (sq : (53:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(53:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full53 ⟨16,(-3),by decide⟩ sq hnz hn


private theorem range59_00 : PairedRange 59 62500 70500 :=
  PairedRange.of_band (p:=59) (lo:=62500) (hi:=70500) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=70500) (ss:=banks59_00)
      (by decide : Nat.Prime 59) checked59_00)

private theorem range59_01 : PairedRange 59 70500 74500 :=
  PairedRange.of_band (p:=59) (lo:=70500) (hi:=74500) (by decide)
    (sevenCheck_sound (lo:=70500) (hi:=74500) (ss:=banks59_01)
      (by decide : Nat.Prime 59) checked59_01)

private theorem range59_02 : PairedRange 59 74500 76500 :=
  PairedRange.of_band (p:=59) (lo:=74500) (hi:=76500) (by decide)
    (sevenCheck_sound (lo:=74500) (hi:=76500) (ss:=banks59_02)
      (by decide : Nat.Prime 59) checked59_02)

private theorem range59_03 : PairedRange 59 76500 80500 :=
  PairedRange.of_band (p:=59) (lo:=76500) (hi:=80500) (by decide)
    (sevenCheck_sound (lo:=76500) (hi:=80500) (ss:=banks59_03)
      (by decide : Nat.Prime 59) checked59_03)

private theorem range59_04 : PairedRange 59 80500 84500 :=
  PairedRange.of_band (p:=59) (lo:=80500) (hi:=84500) (by decide)
    (sevenCheck_sound (lo:=80500) (hi:=84500) (ss:=banks59_04)
      (by decide : Nat.Prime 59) checked59_04)

private theorem range59_05 : PairedRange 59 84500 86500 :=
  PairedRange.of_band (p:=59) (lo:=84500) (hi:=86500) (by decide)
    (sevenCheck_sound (lo:=84500) (hi:=86500) (ss:=banks59_05)
      (by decide : Nat.Prime 59) checked59_05)

private theorem range59_06 : PairedRange 59 86500 90500 :=
  PairedRange.of_band (p:=59) (lo:=86500) (hi:=90500) (by decide)
    (sevenCheck_sound (lo:=86500) (hi:=90500) (ss:=banks59_06)
      (by decide : Nat.Prime 59) checked59_06)

private theorem range59_07 : PairedRange 59 90500 92500 :=
  PairedRange.of_band (p:=59) (lo:=90500) (hi:=92500) (by decide)
    (sevenCheck_sound (lo:=90500) (hi:=92500) (ss:=banks59_07)
      (by decide : Nat.Prime 59) checked59_07)

private theorem range59_08 : PairedRange 59 92500 93000 :=
  PairedRange.of_band (p:=59) (lo:=92500) (hi:=93000) (by decide)
    (sevenCheck_sound (lo:=92500) (hi:=93000) (ss:=banks59_08)
      (by decide : Nat.Prime 59) checked59_08)

private theorem range59_09 : PairedRange 59 93000 95000 :=
  PairedRange.of_band (p:=59) (lo:=93000) (hi:=95000) (by decide)
    (sevenCheck_sound (lo:=93000) (hi:=95000) (ss:=banks59_09)
      (by decide : Nat.Prime 59) checked59_09)

private theorem range59_10 : PairedRange 59 95000 111000 :=
  PairedRange.of_band (p:=59) (lo:=95000) (hi:=111000) (by decide)
    (sevenCheck_sound (lo:=95000) (hi:=111000) (ss:=banks59_10)
      (by decide : Nat.Prime 59) checked59_10)

private theorem range59_11 : PairedRange 59 111000 125000 :=
  PairedRange.of_band (p:=59) (lo:=111000) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=111000) (hi:=125000) (ss:=banks59_11)
      (by decide : Nat.Prime 59) checked59_11)

theorem full59 : PairedRange 59 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range59_00 range59_01) range59_02) range59_03) range59_04) range59_05) range59_06) range59_07) range59_08) range59_09) range59_10) range59_11)

theorem two59 {n : ℕ} {w : ℤ} (sq : (59:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(59:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full59 ⟨6,(-1),by decide⟩ sq hnz hn


private theorem range61_00 : PairedRange 61 62500 63000 :=
  PairedRange.of_band (p:=61) (lo:=62500) (hi:=63000) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=63000) (ss:=banks61_00)
      (by decide : Nat.Prime 61) checked61_00)

private theorem range61_01 : PairedRange 61 63000 67000 :=
  PairedRange.of_band (p:=61) (lo:=63000) (hi:=67000) (by decide)
    (sevenCheck_sound (lo:=63000) (hi:=67000) (ss:=banks61_01)
      (by decide : Nat.Prime 61) checked61_01)

private theorem range61_02 : PairedRange 61 67000 68000 :=
  PairedRange.of_band (p:=61) (lo:=67000) (hi:=68000) (by decide)
    (sevenCheck_sound (lo:=67000) (hi:=68000) (ss:=banks61_02)
      (by decide : Nat.Prime 61) checked61_02)

private theorem range61_03 : PairedRange 61 68000 72000 :=
  PairedRange.of_band (p:=61) (lo:=68000) (hi:=72000) (by decide)
    (sevenCheck_sound (lo:=68000) (hi:=72000) (ss:=banks61_03)
      (by decide : Nat.Prime 61) checked61_03)

private theorem range61_04 : PairedRange 61 72000 76000 :=
  PairedRange.of_band (p:=61) (lo:=72000) (hi:=76000) (by decide)
    (sevenCheck_sound (lo:=72000) (hi:=76000) (ss:=banks61_04)
      (by decide : Nat.Prime 61) checked61_04)

private theorem range61_05 : PairedRange 61 76000 84000 :=
  PairedRange.of_band (p:=61) (lo:=76000) (hi:=84000) (by decide)
    (sevenCheck_sound (lo:=76000) (hi:=84000) (ss:=banks61_05)
      (by decide : Nat.Prime 61) checked61_05)

private theorem range61_06 : PairedRange 61 84000 92000 :=
  PairedRange.of_band (p:=61) (lo:=84000) (hi:=92000) (by decide)
    (sevenCheck_sound (lo:=84000) (hi:=92000) (ss:=banks61_06)
      (by decide : Nat.Prime 61) checked61_06)

private theorem range61_07 : PairedRange 61 92000 93000 :=
  PairedRange.of_band (p:=61) (lo:=92000) (hi:=93000) (by decide)
    (sevenCheck_sound (lo:=92000) (hi:=93000) (ss:=banks61_07)
      (by decide : Nat.Prime 61) checked61_07)

private theorem range61_08 : PairedRange 61 93000 101000 :=
  PairedRange.of_band (p:=61) (lo:=93000) (hi:=101000) (by decide)
    (sevenCheck_sound (lo:=93000) (hi:=101000) (ss:=banks61_08)
      (by decide : Nat.Prime 61) checked61_08)

private theorem range61_09 : PairedRange 61 101000 105000 :=
  PairedRange.of_band (p:=61) (lo:=101000) (hi:=105000) (by decide)
    (sevenCheck_sound (lo:=101000) (hi:=105000) (ss:=banks61_09)
      (by decide : Nat.Prime 61) checked61_09)

private theorem range61_10 : PairedRange 61 105000 109000 :=
  PairedRange.of_band (p:=61) (lo:=105000) (hi:=109000) (by decide)
    (sevenCheck_sound (lo:=105000) (hi:=109000) (ss:=banks61_10)
      (by decide : Nat.Prime 61) checked61_10)

private theorem range61_11 : PairedRange 61 109000 117000 :=
  PairedRange.of_band (p:=61) (lo:=109000) (hi:=117000) (by decide)
    (sevenCheck_sound (lo:=109000) (hi:=117000) (ss:=banks61_11)
      (by decide : Nat.Prime 61) checked61_11)

private theorem range61_12 : PairedRange 61 117000 125000 :=
  PairedRange.of_band (p:=61) (lo:=117000) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=117000) (hi:=125000) (ss:=banks61_12)
      (by decide : Nat.Prime 61) checked61_12)

theorem full61 : PairedRange 61 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range61_00 range61_01) range61_02) range61_03) range61_04) range61_05) range61_06) range61_07) range61_08) range61_09) range61_10) range61_11) range61_12)

theorem two61 {n : ℕ} {w : ℤ} (sq : (61:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(61:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full61 ⟨55,(-9),by decide⟩ sq hnz hn


private theorem range67_00 : PairedRange 67 62500 64500 :=
  PairedRange.of_band (p:=67) (lo:=62500) (hi:=64500) (by decide)
    (sevenCheck_sound (lo:=62500) (hi:=64500) (ss:=banks67_00)
      (by decide : Nat.Prime 67) checked67_00)

private theorem range67_01 : PairedRange 67 64500 65500 :=
  PairedRange.of_band (p:=67) (lo:=64500) (hi:=65500) (by decide)
    (sevenCheck_sound (lo:=64500) (hi:=65500) (ss:=banks67_01)
      (by decide : Nat.Prime 67) checked67_01)

private theorem range67_02 : PairedRange 67 65500 67500 :=
  PairedRange.of_band (p:=67) (lo:=65500) (hi:=67500) (by decide)
    (sevenCheck_sound (lo:=65500) (hi:=67500) (ss:=banks67_02)
      (by decide : Nat.Prime 67) checked67_02)

private theorem range67_03 : PairedRange 67 67500 68500 :=
  PairedRange.of_band (p:=67) (lo:=67500) (hi:=68500) (by decide)
    (sevenCheck_sound (lo:=67500) (hi:=68500) (ss:=banks67_03)
      (by decide : Nat.Prime 67) checked67_03)

private theorem range67_04 : PairedRange 67 68500 70500 :=
  PairedRange.of_band (p:=67) (lo:=68500) (hi:=70500) (by decide)
    (sevenCheck_sound (lo:=68500) (hi:=70500) (ss:=banks67_04)
      (by decide : Nat.Prime 67) checked67_04)

private theorem range67_05 : PairedRange 67 70500 71500 :=
  PairedRange.of_band (p:=67) (lo:=70500) (hi:=71500) (by decide)
    (sevenCheck_sound (lo:=70500) (hi:=71500) (ss:=banks67_05)
      (by decide : Nat.Prime 67) checked67_05)

private theorem range67_06 : PairedRange 67 71500 73500 :=
  PairedRange.of_band (p:=67) (lo:=71500) (hi:=73500) (by decide)
    (sevenCheck_sound (lo:=71500) (hi:=73500) (ss:=banks67_06)
      (by decide : Nat.Prime 67) checked67_06)

private theorem range67_07 : PairedRange 67 73500 74500 :=
  PairedRange.of_band (p:=67) (lo:=73500) (hi:=74500) (by decide)
    (sevenCheck_sound (lo:=73500) (hi:=74500) (ss:=banks67_07)
      (by decide : Nat.Prime 67) checked67_07)

private theorem range67_08 : PairedRange 67 74500 78500 :=
  PairedRange.of_band (p:=67) (lo:=74500) (hi:=78500) (by decide)
    (sevenCheck_sound (lo:=74500) (hi:=78500) (ss:=banks67_08)
      (by decide : Nat.Prime 67) checked67_08)

private theorem range67_09 : PairedRange 67 78500 79500 :=
  PairedRange.of_band (p:=67) (lo:=78500) (hi:=79500) (by decide)
    (sevenCheck_sound (lo:=78500) (hi:=79500) (ss:=banks67_09)
      (by decide : Nat.Prime 67) checked67_09)

private theorem range67_10 : PairedRange 67 79500 80500 :=
  PairedRange.of_band (p:=67) (lo:=79500) (hi:=80500) (by decide)
    (sevenCheck_sound (lo:=79500) (hi:=80500) (ss:=banks67_10)
      (by decide : Nat.Prime 67) checked67_10)

private theorem range67_11 : PairedRange 67 80500 81500 :=
  PairedRange.of_band (p:=67) (lo:=80500) (hi:=81500) (by decide)
    (sevenCheck_sound (lo:=80500) (hi:=81500) (ss:=banks67_11)
      (by decide : Nat.Prime 67) checked67_11)

private theorem range67_12 : PairedRange 67 81500 83500 :=
  PairedRange.of_band (p:=67) (lo:=81500) (hi:=83500) (by decide)
    (sevenCheck_sound (lo:=81500) (hi:=83500) (ss:=banks67_12)
      (by decide : Nat.Prime 67) checked67_12)

private theorem range67_13 : PairedRange 67 83500 84500 :=
  PairedRange.of_band (p:=67) (lo:=83500) (hi:=84500) (by decide)
    (sevenCheck_sound (lo:=83500) (hi:=84500) (ss:=banks67_13)
      (by decide : Nat.Prime 67) checked67_13)

private theorem range67_14 : PairedRange 67 84500 88500 :=
  PairedRange.of_band (p:=67) (lo:=84500) (hi:=88500) (by decide)
    (sevenCheck_sound (lo:=84500) (hi:=88500) (ss:=banks67_14)
      (by decide : Nat.Prime 67) checked67_14)

private theorem range67_15 : PairedRange 67 88500 96500 :=
  PairedRange.of_band (p:=67) (lo:=88500) (hi:=96500) (by decide)
    (sevenCheck_sound (lo:=88500) (hi:=96500) (ss:=banks67_15)
      (by decide : Nat.Prime 67) checked67_15)

private theorem range67_16 : PairedRange 67 96500 104500 :=
  PairedRange.of_band (p:=67) (lo:=96500) (hi:=104500) (by decide)
    (sevenCheck_sound (lo:=96500) (hi:=104500) (ss:=banks67_16)
      (by decide : Nat.Prime 67) checked67_16)

private theorem range67_17 : PairedRange 67 104500 112500 :=
  PairedRange.of_band (p:=67) (lo:=104500) (hi:=112500) (by decide)
    (sevenCheck_sound (lo:=104500) (hi:=112500) (ss:=banks67_17)
      (by decide : Nat.Prime 67) checked67_17)

private theorem range67_18 : PairedRange 67 112500 125000 :=
  PairedRange.of_band (p:=67) (lo:=112500) (hi:=125000) (by decide)
    (sevenCheck_sound (lo:=112500) (hi:=125000) (ss:=banks67_18)
      (by decide : Nat.Prime 67) checked67_18)

theorem full67 : PairedRange 67 62500 125000 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join range67_00 range67_01) range67_02) range67_03) range67_04) range67_05) range67_06) range67_07) range67_08) range67_09) range67_10) range67_11) range67_12) range67_13) range67_14) range67_15) range67_16) range67_17) range67_18)

theorem two67 {n : ℕ} {w : ℤ} (sq : (67:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hnz : ¬(67:ℤ) ∣ w) (hn : 9765625000 ≤ n) : TwoPractical n :=
  seven_prime_start full67 ⟨47,(-7),by decide⟩ sq hnz hn


end HeptagonalAnnulus.PrimeFormal.SevenBatch

namespace HeptagonalAnnulus.PrimeFormal

/-- Lift the prescribed root at p independently of the parity selected at 2. -/
theorem master_at_prime {n p : ℕ} {w : ℤ} (a b : ℕ) (E : Fin 2)
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (sq : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9)) :
    ∃ z : ℤ, z%2=E.val ∧ 2*((2^a*5^b*p:ℕ):ℤ) ∣ residual n z := by
  obtain ⟨x,hx,_⟩:=PrimeRoots.of_discriminant cop sq
  let D : ℕ := 2^a*5^b
  obtain ⟨y,hy,_,_,hd⟩ := centered_roots n a b D rfl E
  have hcop : IsCoprime ((2:ℤ)*5) (p:ℤ) := by norm_num; exact cop
  obtain ⟨h2,h5⟩ := IsCoprime.mul_left_iff.mp hcop
  have hD : IsCoprime (2*(D:ℤ)) (p:ℤ) := by
    dsimp [D]; push_cast
    exact h2.mul_left (h2.pow_left.mul_left h5.pow_left)
  have hdv : 2*(D:ℤ) ∣ 2*((2*D:ℕ):ℤ) := by
    refine ⟨2,?_⟩
    push_cast; ring
  obtain ⟨z,hz,hroot,_⟩ := coprime_root_pair hD (dvd_mul_right 2 (D:ℤ)) (hdv.trans hd) hx
  refine ⟨z,hz.trans hy,?_⟩
  convert hroot using 1 <;> dsimp [D] <;> push_cast <;> ring

/-- Any all-phase bank for a square discriminant gives distinct signed indices at every dyadic scale. -/
theorem one_prime_two {n lo hi h A F p : ℕ} {w : ℤ} (hlo : 0 < lo)
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (sq : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (cover : ∀ x : ℝ, BankArc lo hi (2^A*5^F*p) x)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) : TwoPractical n := by
  have for_parity (E : Fin 2) : ∃ k : ℤ, k%2=E.val ∧ witness n k := by
    obtain ⟨z,hz,hd⟩ := master_at_prime (h+A) F E cop sq
    have hbig : 2^(h+A)*5^F*p=2^h*(2^A*5^F*p) := by rw [pow_add]; ring
    rw [hbig] at hd
    obtain ⟨k,hk,hgood⟩ := use_arc hlo hd (cover _) low high
    exact ⟨k,hk.trans hz,hgood⟩
  obtain ⟨x,hx,t,ht,pt,ex⟩ := for_parity 0
  obtain ⟨y,hy,u,hu,pu,ey⟩ := for_parity 1
  have hxy : x ≠ y := by rintro rfl; omega
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

def PrimeRange (p L H : ℕ) : Prop :=
  ∀ i : ℕ, L ≤ i → i < H →
    ∃ lo hi A F : ℕ, 0 < lo ∧ lo ≤ i ∧ i < hi ∧
      ∀ x : ℝ, BankArc lo hi (2^A*5^F*p) x

theorem PrimeRange.of_band {p lo hi A F : ℕ} (hp : 0 < lo)
    (bank : ∀ x : ℝ, BankArc lo hi (2^A*5^F*p) x) : PrimeRange p lo hi :=
  fun _ h1 h2 => ⟨lo,hi,A,F,hp,h1,h2,bank⟩

theorem PrimeRange.join {p a b c : ℕ} (left : PrimeRange p a b) (right : PrimeRange p b c) :
    PrimeRange p a c := by
  intro i ha hc
  by_cases hb : i < b
  · exact left i ha hb
  · exact right i (by omega) hc

theorem prime_octave {p B n : ℕ} {w : ℤ} (hB : 0 < B) (H : PrimeRange p B (2*B))
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (square : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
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
  exact one_prime_two (h:=h) hlo cop square hband (by simpa only [Nat.mul_comm _ 5] using ls)
    (by simpa only [Nat.mul_comm _ 5] using us.le)

theorem ten_prime_start {p n : ℕ} {w : ℤ} (H : PrimeRange p 62500 125000)
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (square : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 9765625000 ≤ n) : TwoPractical n :=
  prime_octave (B:=62500) (by decide) H cop square (by omega)

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_0 : PrimeRange 3 62500 66500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=7) (p:=3) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_1 : PrimeRange 3 66500 77500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=10) (p:=3) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_2 : PrimeRange 3 77500 96500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=10) (p:=3) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_3 : PrimeRange 3 96500 104500 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (fuel:=3) (p:=3) (u:=2) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_4 : PrimeRange 3 104500 117500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=8) (p:=3) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_5 : PrimeRange 3 117500 122500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=8) (p:=3) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed3_6 : PrimeRange 3 122500 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=8) (p:=3) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime3Block00 : PrimeRange 3 62500 125000 :=
  (PrimeRange.join (PrimeRange.join seed3_0 (PrimeRange.join seed3_1 seed3_2)) (PrimeRange.join (PrimeRange.join seed3_3 seed3_4) (PrimeRange.join seed3_5 seed3_6)))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_3 {n : ℕ} {w : ℤ} (sq : (3:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=3) rangePrime3Block00 ⟨1,(-3),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_0 : PrimeRange 7 62500 68500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=30) (p:=7) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_1 : PrimeRange 7 68500 72000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=26) (p:=7) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_2 : PrimeRange 7 72000 83000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=16) (p:=7) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_3 : PrimeRange 7 83000 87000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=14) (p:=7) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_4 : PrimeRange 7 87000 90500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=14) (p:=7) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_5 : PrimeRange 7 90500 104500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=16) (p:=7) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_6 : PrimeRange 7 104500 112500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=14) (p:=7) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed7_7 : PrimeRange 7 112500 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=14) (p:=7) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime7Block00 : PrimeRange 7 62500 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed7_0 seed7_1) (PrimeRange.join seed7_2 seed7_3)) (PrimeRange.join (PrimeRange.join seed7_4 seed7_5) (PrimeRange.join seed7_6 seed7_7)))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_7 {n : ℕ} {w : ℤ} (sq : (7:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=7) rangePrime7Block00 ⟨5,(-7),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_0 : PrimeRange 11 62500 66500 :=
  PrimeRange.of_band (A:=13) (F:=2) (by decide)
    (bankCheck_sound (fuel:=54) (p:=11) (u:=7) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_1 : PrimeRange 11 66500 69000 :=
  PrimeRange.of_band (A:=11) (F:=2) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=5) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_2 : PrimeRange 11 69000 70500 :=
  PrimeRange.of_band (A:=11) (F:=2) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=5) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_3 : PrimeRange 11 70500 73000 :=
  PrimeRange.of_band (A:=11) (F:=2) (by decide)
    (bankCheck_sound (fuel:=10) (p:=11) (u:=5) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_4 : PrimeRange 11 73000 80500 :=
  PrimeRange.of_band (A:=13) (F:=2) (by decide)
    (bankCheck_sound (fuel:=44) (p:=11) (u:=7) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_5 : PrimeRange 11 80500 86000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_6 : PrimeRange 11 86000 89000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_7 : PrimeRange 11 89000 91000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=10) (p:=11) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_8 : PrimeRange 11 91000 100500 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (fuel:=44) (p:=11) (u:=5) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_9 : PrimeRange 11 100500 107500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=28) (p:=11) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_10 : PrimeRange 11 107500 111000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=28) (p:=11) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_11 : PrimeRange 11 111000 113000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime11Block00 : PrimeRange 11 62500 113000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed11_0 (PrimeRange.join seed11_1 seed11_2)) (PrimeRange.join seed11_3 (PrimeRange.join seed11_4 seed11_5))) (PrimeRange.join (PrimeRange.join seed11_6 (PrimeRange.join seed11_7 seed11_8)) (PrimeRange.join seed11_9 (PrimeRange.join seed11_10 seed11_11))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_12 : PrimeRange 11 113000 121000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=20) (p:=11) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_13 : PrimeRange 11 121000 123500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed11_14 : PrimeRange 11 123500 125000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=18) (p:=11) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime11Block01 : PrimeRange 11 113000 125000 :=
  (PrimeRange.join seed11_12 (PrimeRange.join seed11_13 seed11_14))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_11 {n : ℕ} {w : ℤ} (sq : (11:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=11) (PrimeRange.join rangePrime11Block00 rangePrime11Block01) ⟨10,(-9),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_0 : PrimeRange 13 62500 65500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=42) (p:=13) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_1 : PrimeRange 13 65500 73500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=46) (p:=13) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_2 : PrimeRange 13 73500 80000 :=
  PrimeRange.of_band (A:=13) (F:=2) (by decide)
    (bankCheck_sound (fuel:=56) (p:=13) (u:=7) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_3 : PrimeRange 13 80000 83500 :=
  PrimeRange.of_band (A:=13) (F:=2) (by decide)
    (bankCheck_sound (fuel:=50) (p:=13) (u:=7) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_4 : PrimeRange 13 83500 86000 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (fuel:=12) (p:=13) (u:=2) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_5 : PrimeRange 13 86000 98000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=26) (p:=13) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_6 : PrimeRange 13 98000 104500 :=
  PrimeRange.of_band (A:=13) (F:=2) (by decide)
    (bankCheck_sound (fuel:=50) (p:=13) (u:=7) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_7 : PrimeRange 13 104500 112500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=26) (p:=13) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed13_8 : PrimeRange 13 112500 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=24) (p:=13) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime13Block00 : PrimeRange 13 62500 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed13_0 seed13_1) (PrimeRange.join seed13_2 seed13_3)) (PrimeRange.join (PrimeRange.join seed13_4 seed13_5) (PrimeRange.join seed13_6 (PrimeRange.join seed13_7 seed13_8))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_13 {n : ℕ} {w : ℤ} (sq : (13:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=13) rangePrime13Block00 ⟨4,(-3),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_0 : PrimeRange 17 62500 67000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=38) (p:=17) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_1 : PrimeRange 17 67000 75000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=48) (p:=17) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_2 : PrimeRange 17 75000 84000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=58) (p:=17) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_3 : PrimeRange 17 84000 92000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=48) (p:=17) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_4 : PrimeRange 17 92000 96000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=30) (p:=17) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_5 : PrimeRange 17 96000 106000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=38) (p:=17) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_6 : PrimeRange 17 106000 107500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=34) (p:=17) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_7 : PrimeRange 17 107500 108500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=34) (p:=17) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_8 : PrimeRange 17 108500 109000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=34) (p:=17) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_9 : PrimeRange 17 109000 113000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=20) (p:=17) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed17_10 : PrimeRange 17 113000 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=30) (p:=17) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime17Block00 : PrimeRange 17 62500 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed17_0 seed17_1) (PrimeRange.join seed17_2 (PrimeRange.join seed17_3 seed17_4))) (PrimeRange.join (PrimeRange.join seed17_5 (PrimeRange.join seed17_6 seed17_7)) (PrimeRange.join seed17_8 (PrimeRange.join seed17_9 seed17_10))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_17 {n : ℕ} {w : ℤ} (sq : (17:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=17) rangePrime17Block00 ⟨12,(-7),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_0 : PrimeRange 19 62500 74500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=60) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_1 : PrimeRange 19 74500 80500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=48) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_2 : PrimeRange 19 80500 86000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=44) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_3 : PrimeRange 19 86000 97500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=54) (p:=19) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_4 : PrimeRange 19 97500 109000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=38) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_5 : PrimeRange 19 109000 114000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=36) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_6 : PrimeRange 19 114000 117500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=36) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_7 : PrimeRange 19 117500 119500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=36) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_8 : PrimeRange 19 119500 120500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=36) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_9 : PrimeRange 19 120500 122500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=36) (p:=19) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed19_10 : PrimeRange 19 122500 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=30) (p:=19) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime19Block00 : PrimeRange 19 62500 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed19_0 seed19_1) (PrimeRange.join seed19_2 (PrimeRange.join seed19_3 seed19_4))) (PrimeRange.join (PrimeRange.join seed19_5 (PrimeRange.join seed19_6 seed19_7)) (PrimeRange.join seed19_8 (PrimeRange.join seed19_9 seed19_10))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_19 {n : ℕ} {w : ℤ} (sq : (19:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=19) rangePrime19Block00 ⟨2,(-1),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_0 : PrimeRange 23 62500 74500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=68) (p:=23) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_1 : PrimeRange 23 74500 92500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=70) (p:=23) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_2 : PrimeRange 23 92500 101500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=46) (p:=23) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_3 : PrimeRange 23 101500 105500 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=44) (p:=23) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_4 : PrimeRange 23 105500 110500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=50) (p:=23) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_5 : PrimeRange 23 110500 113000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=48) (p:=23) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_6 : PrimeRange 23 113000 114500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=48) (p:=23) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_7 : PrimeRange 23 114500 115500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=48) (p:=23) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_8 : PrimeRange 23 115500 123500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=46) (p:=23) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed23_9 : PrimeRange 23 123500 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=36) (p:=23) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime23Block00 : PrimeRange 23 62500 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed23_0 seed23_1) (PrimeRange.join seed23_2 (PrimeRange.join seed23_3 seed23_4))) (PrimeRange.join (PrimeRange.join seed23_5 seed23_6) (PrimeRange.join seed23_7 (PrimeRange.join seed23_8 seed23_9))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_23 {n : ℕ} {w : ℤ} (sq : (23:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=23) rangePrime23Block00 ⟨7,(-3),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_0 : PrimeRange 29 62500 70000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=52) (p:=29) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_1 : PrimeRange 29 70000 73000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=42) (p:=29) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_2 : PrimeRange 29 73000 79500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=332) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_3 : PrimeRange 29 79500 92500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=308) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_4 : PrimeRange 29 92500 100000 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=266) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_5 : PrimeRange 29 100000 108000 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=242) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_6 : PrimeRange 29 108000 112000 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=220) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_7 : PrimeRange 29 112000 114000 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=210) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_8 : PrimeRange 29 114000 115500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=208) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_9 : PrimeRange 29 115500 116500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=206) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed29_10 : PrimeRange 29 116500 125000 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=206) (p:=29) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime29Block00 : PrimeRange 29 62500 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed29_0 seed29_1) (PrimeRange.join seed29_2 (PrimeRange.join seed29_3 seed29_4))) (PrimeRange.join (PrimeRange.join seed29_5 (PrimeRange.join seed29_6 seed29_7)) (PrimeRange.join seed29_8 (PrimeRange.join seed29_9 seed29_10))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_29 {n : ℕ} {w : ℤ} (sq : (29:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=29) rangePrime29Block00 ⟨3,(-1),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_0 : PrimeRange 31 62500 64500 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=50) (p:=31) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_1 : PrimeRange 31 64500 65500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=114) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_2 : PrimeRange 31 65500 70500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=110) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_3 : PrimeRange 31 70500 73000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=102) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_4 : PrimeRange 31 73000 78500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=354) (p:=31) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_5 : PrimeRange 31 78500 79500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=86) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_6 : PrimeRange 31 79500 81500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=58) (p:=31) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_7 : PrimeRange 31 81500 83500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=58) (p:=31) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_8 : PrimeRange 31 83500 90000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=56) (p:=31) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_9 : PrimeRange 31 90000 93500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=54) (p:=31) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_10 : PrimeRange 31 93500 95500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=52) (p:=31) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_11 : PrimeRange 31 95500 98000 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=262) (p:=31) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime31Block00 : PrimeRange 31 62500 98000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed31_0 (PrimeRange.join seed31_1 seed31_2)) (PrimeRange.join seed31_3 (PrimeRange.join seed31_4 seed31_5))) (PrimeRange.join (PrimeRange.join seed31_6 (PrimeRange.join seed31_7 seed31_8)) (PrimeRange.join seed31_9 (PrimeRange.join seed31_10 seed31_11))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_12 : PrimeRange 31 98000 99500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=258) (p:=31) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_13 : PrimeRange 31 99500 101500 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=36) (p:=31) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_14 : PrimeRange 31 101500 104500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=72) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_15 : PrimeRange 31 104500 112500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=70) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_16 : PrimeRange 31 112500 117500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=62) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_17 : PrimeRange 31 117500 121000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=62) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_18 : PrimeRange 31 121000 123000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=62) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_19 : PrimeRange 31 123000 124000 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=62) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_20 : PrimeRange 31 124000 124500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=62) (p:=31) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed31_21 : PrimeRange 31 124500 125000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=34) (p:=31) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime31Block01 : PrimeRange 31 98000 125000 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join seed31_12 seed31_13) (PrimeRange.join seed31_14 (PrimeRange.join seed31_15 seed31_16))) (PrimeRange.join (PrimeRange.join seed31_17 seed31_18) (PrimeRange.join seed31_19 (PrimeRange.join seed31_20 seed31_21))))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_31 {n : ℕ} {w : ℤ} (sq : (31:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=31) (PrimeRange.join rangePrime31Block00 rangePrime31Block01) ⟨28,(-9),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

open Sweep

theorem BankArc.enlarge {lo hi M Q : ℕ} {x : ℝ} (h : M ∣ Q)
    (w : BankArc lo hi M x) : BankArc lo hi Q x := by
  obtain ⟨q,r,j,hq,hd,hr,hs,hl,hu⟩ := w
  exact ⟨q,r,j,hq,hd.trans h,hr,hs,hl,hu⟩

def levels (lo hi p u v a : ℕ) : ℕ → ℕ → List (List Row)
  | _,0 => []
  | f,n+1 => bankRows lo hi p u v a f :: levels lo hi p u v a (f+1) n

private theorem level_sound {lo hi p u v a b : ℕ} (hp : p.Prime) (f count : ℕ)
    (hc : f+count ≤ b+1) :
    SoundBanks (BankArc lo hi (master p u v a b)) (2*(master p u v a f:ℤ))
      (levels lo hi p u v a f count) := by
  induction count generalizing f with
  | zero => trivial
  | succ n ih =>
    constructor
    · have hd : master p u v a f ∣ master p u v a b :=
        mul_dvd_mul_right (mul_dvd_mul_left _ (pow_dvd_pow 5 (by omega : v+f≤v+b))) p
      intro s hrow j x hl hu k
      exact BankArc.enlarge hd (bankRows_sound hp hrow j x hl hu k)
    · have hP : 5*(2*(master p u v a f:ℤ))=2*(master p u v a (f+1):ℤ) := by
        unfold master
        rw [show v+(f+1)=(v+f)+1 by omega,pow_succ]
        push_cast
        ring
      rw [hP]
      exact ih (f+1) (by omega)

def levelCheck (fuel lo hi p u v a b : ℕ) : Bool :=
  cover fuel (levels lo hi p u v a 0 (b+1)) (2*(master p u v a 0:ℤ))
    0 (2*(master p u v a 0:ℤ))

theorem levelCheck_sound {fuel lo hi p u v a b : ℕ} (hp : p.Prime)
    (h : levelCheck fuel lo hi p u v a b=true) :
    ∀ x : ℝ, BankArc lo hi (master p u v a b) x := by
  have hs := level_sound (lo:=lo) (hi:=hi) (u:=u) (v:=v) (a:=a) (b:=b) hp 0 (b+1) (by omega)
  have hpos : 0 < 2*(master p u v a 0:ℤ) := by have := hp.pos; unfold master; positivity
  exact all_real hpos (cover_good _ hs h)

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level37_73000 : ∀ x : ℝ, BankArc 73000 77000 (master 37 5 0 9 4) x :=
  levelCheck_sound (fuel:=41) (p:=37) (u:=5) (v:=0) (a:=9) (b:=4)
    (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level37_89500 : ∀ x : ℝ, BankArc 89500 97500 (master 37 2 1 9 4) x :=
  levelCheck_sound (fuel:=21) (p:=37) (u:=2) (v:=1) (a:=9) (b:=4)
    (by decide) (by decide +kernel)

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_0 : PrimeRange 37 62500 66500 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=62) (p:=37) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_1 : PrimeRange 37 66500 73000 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (fuel:=60) (p:=37) (u:=3) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_2 : PrimeRange 37 73000 77000 :=
  PrimeRange.of_band (A:=14) (F:=4) (by decide)
    level37_73000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_3 : PrimeRange 37 77000 78000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=72) (p:=37) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_4 : PrimeRange 37 78000 87500 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (fuel:=114) (p:=37) (u:=2) (v:=2) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_5 : PrimeRange 37 87500 89500 :=
  PrimeRange.of_band (A:=10) (F:=4) (by decide)
    (bankCheck_sound (fuel:=368) (p:=37) (u:=2) (v:=1) (a:=8) (b:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime37Block00 : PrimeRange 37 62500 89500 :=
  (PrimeRange.join (PrimeRange.join seed37_0 (PrimeRange.join seed37_1 seed37_2)) (PrimeRange.join seed37_3 (PrimeRange.join seed37_4 seed37_5)))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_6 : PrimeRange 37 89500 97500 :=
  PrimeRange.of_band (A:=11) (F:=5) (by decide)
    level37_89500

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_7 : PrimeRange 37 97500 102500 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=62) (p:=37) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_8 : PrimeRange 37 102500 114000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=62) (p:=37) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_9 : PrimeRange 37 114000 119000 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (fuel:=52) (p:=37) (u:=6) (v:=0) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem seed37_10 : PrimeRange 37 119000 125000 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (fuel:=60) (p:=37) (u:=4) (v:=1) (a:=6) (b:=2) (by decide) (by decide +kernel))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem rangePrime37Block01 : PrimeRange 37 89500 125000 :=
  (PrimeRange.join (PrimeRange.join seed37_6 seed37_7) (PrimeRange.join seed37_8 (PrimeRange.join seed37_9 seed37_10)))
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal
theorem all_37 {n : ℕ} {w : ℤ} (sq : (37:ℤ) ∣ w^2-(40*(n:ℤ)+9)) (hn : 9765625000 ≤ n) : TwoPractical n :=
  ten_prime_start (p:=37) (PrimeRange.join rangePrime37Block00 rangePrime37Block01) ⟨26,(-7),by decide⟩ sq hn
end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.PrimeFormal

theorem use3 : safeAt (3,3) :=
  safe_of_table (by decide) table3
    (fun _ _ sq nz hn => all_3 sq hn)

theorem use7 : safeAt (7,83) :=
  safe_of_table (by decide) table7
    (fun _ _ sq nz hn => all_7 sq hn)

theorem use11 : safeAt (11,183) :=
  safe_of_table (by decide) table11
    (fun _ _ sq nz hn => all_11 sq hn)

theorem use13 : safeAt (13,443) :=
  safe_of_table (by decide) table13
    (fun _ _ sq nz hn => all_13 sq hn)

theorem use17 : safeAt (17,29847) :=
  safe_of_table (by decide) table17
    (fun _ _ sq nz hn => all_17 sq hn)

theorem use19 : safeAt (19,434611) :=
  safe_of_table (by decide) table19
    (fun _ _ sq nz hn => all_19 sq hn)

theorem use23 : safeAt (23,1326771) :=
  safe_of_table (by decide) table23
    (fun _ _ sq nz hn => all_23 sq hn)

theorem use29 : safeAt (29,243708091) :=
  safe_of_table (by decide) table29
    (fun _ _ sq nz hn => all_29 sq hn)

theorem use31 : safeAt (31,1225696219) :=
  safe_of_table (by decide) table31
    (fun _ _ sq nz hn => all_31 sq hn)

theorem use37 : safeAt (37,63548171219) :=
  safe_of_table (by decide) table37
    (fun _ _ sq nz hn => all_37 sq hn)

theorem use41 : safeAt (41,1122765794739) :=
  safe_of_table (by decide) table41
    (fun _ _ sq nz hn => SevenBatch.two41 sq (nz rfl) hn)

theorem use43 : safeAt (43,3041325445779) :=
  safe_of_table (by decide) table43
    (fun _ _ sq nz hn => SevenBatch.two43 sq (nz rfl) hn)

theorem use47 : safeAt (47,82346748158199) :=
  safe_of_table (by decide) table47
    (fun _ _ sq nz hn => SevenBatch.two47 sq (nz rfl) hn)

theorem use53 : safeAt (53,112181821910487) :=
  safe_of_table (by decide) table53
    (fun _ _ sq nz hn => SevenBatch.two53 sq (nz rfl) hn)

theorem use59 : safeAt (59,425521464322865811) :=
  safe_of_table (by decide) table59
    (fun _ _ sq nz hn => SevenBatch.two59 sq (nz rfl) hn)

theorem use61 : safeAt (61,61999768686426835) :=
  safe_of_table (by decide) table61
    (fun _ _ sq nz hn => SevenBatch.two61 sq (nz rfl) hn)

theorem use67 : safeAt (67,100937574703339858079) :=
  safe_of_table (by decide) table67
    (fun _ _ sq nz hn => SevenBatch.two67 sq (nz rfl) hn)

theorem primeRows_safe : safeRows primeRows :=
  (safeRows_cons use3 (safeRows_cons use7 (safeRows_cons use11 (safeRows_cons use13 (safeRows_cons use17 (safeRows_cons use19 (safeRows_cons use23 (safeRows_cons use29 (safeRows_cons use31 (safeRows_cons use37 (safeRows_cons use41 (safeRows_cons use43 (safeRows_cons use47 (safeRows_cons use53 (safeRows_cons use59 (safeRows_cons use61 (safeRows_cons use67 safeRows_nil)))))))))))))))))

theorem primeHit_two {n : ℕ} (hn : 9765625000 ≤ n) (hit : primeHit n = true) : TwoPractical n :=
  any_hit primeRows_safe hn hit

end HeptagonalAnnulus.PrimeFormal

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

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n lower matched
  exact HeptagonalAnnulus.two_le_ncard (HeptagonalAnnulus.PrimeFormal.primeHit_two lower matched)
