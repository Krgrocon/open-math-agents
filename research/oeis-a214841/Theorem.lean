import Mathlib

/-! A proof of Zhi-Wei Sun's A214841, Remark 4.26(a) of arXiv:1211.1588v26. -/

namespace PracticalComplements

/-- The subset-sum definition of Nat.IsPractical, written with Mathlib Finsets. -/
def practical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ m = ∑ i ∈ s, i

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

namespace PracticalTriples

open PracticalComplements ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem twice_le_sigma_succ {m : ℕ} (hm : practical m) (hm0 : 0 < m) :
    2*m ≤ σ 1 m+1 := by
  obtain ⟨s, hs, he⟩ := hm (m-1) (by omega)
  have hi : m ∉ s := by
    intro h
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h
    omega
  have hsub : insert m s ⊆ m.divisors :=
    Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl,hm0.ne'⟩) hs
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i : ℕ => i) (by intros; omega)
  rw [Finset.sum_insert hi, ← ArithmeticFunction.sigma_one_apply] at hle
  omega

theorem mul_double {m j : ℕ} (hm : practical m) (hm0 : 0 < m) (hj : 0 < j)
    (h : j ≤ 2*m) : practical (m*j) := by
  by_contra hnot
  obtain ⟨c,b,hcb,hbig,hcop,hrough⟩ :=
    has_practical_component (Nat.mul_pos hm0 hj) (fun hh => hnot hh.2)
  have hc : 0 < c := by by_contra! hz; simp_all
  have hmc : m ∣ c := practical_divisor_dvd_prefix hc ⟨hm0,hm⟩
    (hcb ▸ dvd_mul_right m j) hrough
  have hjs : j ≤ σ 1 c+1 := by
    obtain ⟨k,hk⟩ := hmc
    by_cases he : k=1
    · have e : c=m := by simpa [he] using hk
      exact e ▸ h.trans (twice_le_sigma_succ hm hm0)
    · have hge : 2≤k := by
        by_cases hz : k=0
        · simp_all
        · omega
      have hmul := Nat.mul_le_mul_left m hge
      have := whole_le_sigma hc
      omega
  have hcop' : (m*j).Coprime b :=
    (Nat.Coprime.coprime_dvd_left hmc hcop).mul_left (coprime_to_tail hj hjs hrough)
  have hd : b ∣ m*j := hcb.symm ▸ dvd_mul_left b c
  have e := hcop'.gcd_eq_one
  rw [Nat.gcd_eq_right hd] at e
  omega

end PracticalTriples

namespace PracticalComplements
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def fullCover (c : ℕ) : Prop :=
  ∀ m, m ≤ ∑ d ∈ c.divisors, d → m ∈ subsetSums (c.divisors : Set ℕ)

private theorem practical_of_cover {c : ℕ} (hc : 0 < c) (h : fullCover c) : practical c := by
  intro m hm
  exact h m (hm.trans (by simpa only [sigma_one_apply] using whole_le_sigma hc))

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

end PracticalComplements

namespace SunHalfPractical
open PracticalComplements

def Rep (n : ℕ) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ practical p ∧ practical q ∧ p < n ∧ q < n ∧
    2*n = 2*p + q

private def unionBits (xs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  xs.foldl (fun a x => a ||| f x) 0

private theorem bit_union (xs : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (unionBits xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  have aux (ys : List ℕ) (a : ℕ) :
      (ys.foldl (fun z x => z ||| f x) a).testBit i = true ↔
        a.testBit i = true ∨ ∃ x ∈ ys, (f x).testBit i = true := by
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      aesop
  simpa [unionBits] using aux xs 0

private def oneBit (n : ℕ) : ℕ := 1 <<< n

private theorem bit_one (n i : ℕ) : (oneBit n).testBit i = true ↔ i = n := by
  simp only [oneBit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private def valid (bits : ℕ) : Prop := ∀ n, bits.testBit n = true → 0 < n ∧ practical n

private theorem cp1 : practical 1 := practical_one
private theorem cp2 : practical 2 := PracticalTriples.mul_double (m:=1) (j:=2) cp1 (by decide) (by decide) (by decide)
private theorem cp4 : practical 4 := PracticalTriples.mul_double (m:=2) (j:=2) cp2 (by decide) (by decide) (by decide)
private theorem cp6 : practical 6 := PracticalTriples.mul_double (m:=2) (j:=3) cp2 (by decide) (by decide) (by decide)
private theorem cp8 : practical 8 := PracticalTriples.mul_double (m:=2) (j:=4) cp2 (by decide) (by decide) (by decide)
private theorem cp12 : practical 12 := PracticalTriples.mul_double (m:=4) (j:=3) cp4 (by decide) (by decide) (by decide)
private theorem cp16 : practical 16 := PracticalTriples.mul_double (m:=4) (j:=4) cp4 (by decide) (by decide) (by decide)
private theorem cp18 : practical 18 := PracticalTriples.mul_double (m:=6) (j:=3) cp6 (by decide) (by decide) (by decide)
private theorem cp20 : practical 20 := PracticalTriples.mul_double (m:=4) (j:=5) cp4 (by decide) (by decide) (by decide)
private theorem cp24 : practical 24 := PracticalTriples.mul_double (m:=4) (j:=6) cp4 (by decide) (by decide) (by decide)
private theorem cp28 : practical 28 := PracticalTriples.mul_double (m:=4) (j:=7) cp4 (by decide) (by decide) (by decide)
private theorem cp30 : practical 30 := PracticalTriples.mul_double (m:=6) (j:=5) cp6 (by decide) (by decide) (by decide)
private theorem cp32 : practical 32 := PracticalTriples.mul_double (m:=4) (j:=8) cp4 (by decide) (by decide) (by decide)
private theorem cp36 : practical 36 := PracticalTriples.mul_double (m:=6) (j:=6) cp6 (by decide) (by decide) (by decide)
private theorem cp40 : practical 40 := PracticalTriples.mul_double (m:=8) (j:=5) cp8 (by decide) (by decide) (by decide)
private theorem cp42 : practical 42 := PracticalTriples.mul_double (m:=6) (j:=7) cp6 (by decide) (by decide) (by decide)
private theorem cp48 : practical 48 := PracticalTriples.mul_double (m:=6) (j:=8) cp6 (by decide) (by decide) (by decide)
private theorem cp54 : practical 54 := PracticalTriples.mul_double (m:=6) (j:=9) cp6 (by decide) (by decide) (by decide)
private theorem cp56 : practical 56 := PracticalTriples.mul_double (m:=8) (j:=7) cp8 (by decide) (by decide) (by decide)
private theorem cp60 : practical 60 := PracticalTriples.mul_double (m:=6) (j:=10) cp6 (by decide) (by decide) (by decide)
private theorem cp64 : practical 64 := PracticalTriples.mul_double (m:=8) (j:=8) cp8 (by decide) (by decide) (by decide)
private theorem cp66 : practical 66 := PracticalTriples.mul_double (m:=6) (j:=11) cp6 (by decide) (by decide) (by decide)
private theorem cp72 : practical 72 := PracticalTriples.mul_double (m:=6) (j:=12) cp6 (by decide) (by decide) (by decide)
private theorem cp80 : practical 80 := PracticalTriples.mul_double (m:=8) (j:=10) cp8 (by decide) (by decide) (by decide)
private theorem cp84 : practical 84 := PracticalTriples.mul_double (m:=12) (j:=7) cp12 (by decide) (by decide) (by decide)
private theorem cp88 : practical 88 := PracticalTriples.mul_double (m:=8) (j:=11) cp8 (by decide) (by decide) (by decide)
private theorem cp90 : practical 90 := PracticalTriples.mul_double (m:=18) (j:=5) cp18 (by decide) (by decide) (by decide)
private theorem cp96 : practical 96 := PracticalTriples.mul_double (m:=8) (j:=12) cp8 (by decide) (by decide) (by decide)

private def cores : List {m : ℕ // 0 < m ∧ practical m} :=
  [⟨1,by decide,cp1⟩,
   ⟨2,by decide,cp2⟩,
   ⟨4,by decide,cp4⟩,
   ⟨6,by decide,cp6⟩,
   ⟨8,by decide,cp8⟩,
   ⟨12,by decide,cp12⟩,
   ⟨16,by decide,cp16⟩,
   ⟨18,by decide,cp18⟩,
   ⟨20,by decide,cp20⟩,
   ⟨24,by decide,cp24⟩,
   ⟨28,by decide,cp28⟩,
   ⟨30,by decide,cp30⟩,
   ⟨32,by decide,cp32⟩,
   ⟨36,by decide,cp36⟩,
   ⟨40,by decide,cp40⟩,
   ⟨42,by decide,cp42⟩,
   ⟨48,by decide,cp48⟩,
   ⟨54,by decide,cp54⟩,
   ⟨56,by decide,cp56⟩,
   ⟨60,by decide,cp60⟩,
   ⟨64,by decide,cp64⟩,
   ⟨66,by decide,cp66⟩,
   ⟨72,by decide,cp72⟩,
   ⟨80,by decide,cp80⟩,
   ⟨84,by decide,cp84⟩,
   ⟨88,by decide,cp88⟩,
   ⟨90,by decide,cp90⟩,
   ⟨96,by decide,cp96⟩]

private def row (m : ℕ) : ℕ :=
  unionBits (List.range (min (2*m) (9600/m))) (fun j => oneBit (m*(j+1)))

private def practicalTable : ℕ := unionBits (cores.map Subtype.val) row

private theorem table_valid : valid practicalTable := by
  intro n hn
  obtain ⟨m,hm,hr⟩ := (bit_union _ _ _).mp hn
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨j,hj,h⟩ := (bit_union _ _ _).mp hr
  obtain rfl := (bit_one _ _).mp h
  simp only [List.mem_range] at hj
  exact ⟨Nat.mul_pos u.property.1 (by omega), PracticalTriples.mul_double u.property.2 u.property.1 (by omega) (by omega)⟩

private def checkedBits : ℕ := 0x1010001000000001000010001001000000000040101000101000000000001000000011001000001010040000001000001000100001000001101000001000000040001010000010001000001001001000100000001000041000101000001000001001000010001000000000001040101000000000000001041000100000000001001010041010000040001001100001001000001000001000040040101000000011000000001010001040101000001000141000001001001010040001100010001001000000000050101041001000000010001000001000001000041010140001100001001000100011001040001000001000001041001000100010041000101010000001100000001011040040001000101000001001000010001000040001101040101001000000101010001040000010000001001010041000001000041000100001001001001011001010000040001001001010001000101000001001140011101000040001001000001010000041100011001000001010000040101001041000100000001001100000001011001050041000001000001000100001000000141000101000001051001001000010001041001000100000101001001000040010041010101001001001100010001010101040001040101011001001000040101000040001101001101011041010001011001040100001001040001000001001100050041001140010100001001000001010100041001010140001001000101010040001041010101000001011000041101011101041000010001000041000001011001011040000101040001001101011000010001050041001000040101001100010001040041010100011100001001000140010001040101000001001001050001001001001141040101001041001100000001010000051001041101010041001001000001000140011101001001011101000000050001041000011001010101001041000100011041000141000001041001010001011100050101000041010001040101001001010040041101000100001001001001010041040041010001001101001101040101000041001100050041011040011001010101040001000101041001010040011001001041000141041000011001000101010041050101011001011101040001000041000141001141010041001001050101050100041001010001000041010100041101001140051101040001001001001140011001051140001101040001010101001000050041010101001001041101041041011001050001000040011101041001010141041141000101000140011041010101011001041100050101001101011001000041010041041100001101051040011001050101040141011000011041000141041011040141011101111140051001001000051101041111010041001001110041050100001041050141050011001101040101111041051041001101000101041111051001010141101141010001051141001101050051040001011001140141011001011041110141040151041101001001110041111101041011040141051011050141110041101151050101001141011141140111010051041101151041011141111001041111051151001101051041101141011111051101051141051151151156

private theorem checked_valid : valid checkedBits := by
  have h : practicalTable = checkedBits := by decide +kernel
  rw [← h]
  exact table_valid

private def choices : List ℕ :=
  [1,2,3,4,6,117,80,15,588,250,9,231,414,75,968,525,496,27,135,825,429,1692,
   1107,742,1407,405,98,945,999,28,171,1029,2670,783,33,99,1053,1904,40,
   1305,375,1302,21,1971,3124,1449,3375,3597,66,3003,609,1652,3735,189,693,
   195,1950,3105,8,243,351]

private def totals (bits : ℕ) : ℕ :=
  unionBits choices (fun k => if bits.testBit (2*k) then
    (bits >>> (k+1)) <<< (2*k+1) else 0)

private theorem totals_sound {bits n : ℕ} (hb : valid bits)
    (h : (totals bits).testBit n = true) : Rep n := by
  obtain ⟨k,_,hk⟩ := (bit_union _ _ _).mp h
  split at hk
  next hq =>
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight] at hk
    let p := n - (2*k+1) + (k+1)
    have hbit : bits.testBit p = true := by simpa [p,Nat.add_comm] using hk.2
    obtain ⟨hpos,hp⟩ := hb p hbit
    obtain ⟨hqpos,hqpr⟩ := hb (2*k) hq
    have he : n = p + k := by dsimp [p]; omega
    exact ⟨p,2*k,hpos,hqpos,hp,hqpr,by omega,by omega,by omega⟩
  next => simp at hk

private def mask : ℕ := 2^9601-1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem coverage : ((totals checkedBits ||| 31) &&& mask) = mask := by
  decide +kernel

theorem finite_base {n : ℕ} (hn : 5 ≤ n) (hu : n ≤ 9600) : Rep n := by
  have hmask : mask.testBit n = true := by
    rw [mask,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  have h := congrArg (fun v : ℕ => v.testBit n) coverage
  have hsmall : (31 : ℕ).testBit n = false := by
    change (2^5-1 : ℕ).testBit n = false
    rw [Nat.testBit_two_pow_sub_one]
    simp [show ¬n<5 by omega]
  simp only [Nat.testBit_and,Nat.testBit_or,hmask,hsmall,Bool.or_false,
    Bool.and_true] at h
  exact totals_sound checked_valid h

end SunHalfPractical

namespace SunHalfPractical

open PracticalComplements PracticalTriples

private def Scale (n : ℕ) : Prop :=
  ∃ P : ℕ, 2 ≤ P ∧ Nat.Coprime 3 P ∧ practical P ∧
    3*P^2+2 ≤ 2*n ∧ n ≤ 2*P^2

private theorem core140 : practical 140 := by
  have h := practical_base 2 1 5 (by decide) (by decide)
  exact mul_double (m:=20) (j:=7) h (by decide) (by decide) (by decide)

private theorem start_scale {n : ℕ} (lo : 9601 ≤ n) (hi : n ≤ 38404) : Scale n := by
  by_cases h : n ≤ 12800
  · exact ⟨80,by decide,by decide,practical_base 4 1 5 (by decide) (by decide),by omega,by omega⟩
  by_cases h : n ≤ 15488
  · exact ⟨88,by decide,by decide,practical_base 3 1 11 (by decide) (by decide),by omega,by omega⟩
  by_cases h : n ≤ 20000
  · exact ⟨100,by decide,by decide,practical_base 2 2 5 (by decide) (by decide),by omega,by omega⟩
  by_cases h : n ≤ 25088
  · exact ⟨112,by decide,by decide,practical_base 4 1 7 (by decide) (by decide),by omega,by omega⟩
  by_cases h : n ≤ 32768
  · exact ⟨128,by decide,by decide,practical_base 6 1 2 (by decide) (by decide),by omega,by omega⟩
  exact ⟨140,by decide,by decide,core140,by omega,by omega⟩

private theorem scale_large (n : ℕ) (hn : 9601 ≤ n) : Scale n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 38404
    · exact start_scale hn small
    let m := (n+3)/4
    have hbounds : n ≤ 4*m ∧ 4*m ≤ n+3 := by dsimp [m]; omega
    obtain ⟨P,hP,hc,hpr,hlo,hhi⟩ := ih m (by dsimp [m]; omega) (by dsimp [m]; omega)
    refine ⟨P*2,by omega,hc.mul_right (by decide),mul_double hpr (by omega) (by decide)
      (by omega),?_,?_⟩ <;> nlinarith only [hlo,hhi,hbounds.1,hbounds.2]

private theorem choose_three_power (P : ℕ) (hP : 2 ≤ P) :
    ∃ b : ℕ, P ≤ 4*3^b ∧ 4*3^b < 3*P := by
  have hall (k : ℕ) : k ≤ 4*3^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      have : 0 < 3^k := by positivity
      omega
  have hex : ∃ b : ℕ, P ≤ 4*3^b := ⟨P,hall P⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases h : Nat.find hex with
  | zero => simp only [pow_zero,mul_one]; omega
  | succ i =>
    have hprev := Nat.find_min hex (show i < Nat.find hex by omega)
    rw [pow_succ]
    omega

private theorem positive_residue {R P n : ℕ} (hR : 0 < R) (hP : 0 < P)
    (hc : R.Coprime P) :
    ∃ v : ℕ, 0 < v ∧ v ≤ R*P ∧ R ∣ v ∧ Nat.ModEq P v n := by
  let w := Nat.chineseRemainder hc 0 n
  have hw := Nat.chineseRemainder_lt_mul hc 0 n hR.ne' hP.ne'
  by_cases hz : w.val=0
  · have eq : Nat.ModEq P 0 n := hz ▸ w.property.2
    exact ⟨R*P,Nat.mul_pos hR hP,le_rfl,dvd_mul_right R P,
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left P R)).trans eq⟩
  · exact ⟨w.val,Nat.pos_of_ne_zero hz,hw.le,Nat.modEq_zero_iff_dvd.mp w.property.1,w.property.2⟩

theorem large {n : ℕ} (hn : 9601 ≤ n) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ practical p ∧ practical q ∧
      p < n ∧ q < n ∧ 2*n = 2*p+q := by
  obtain ⟨P,hP,hcop,hpr,hlo,hhi⟩ := scale_large n hn
  obtain ⟨b,hBs,hBl⟩ := choose_three_power P hP
  let R := 3^b
  have hR : 0 < R := by dsimp [R]; positivity
  change P ≤ 4*R at hBs
  change 4*R < 3*P at hBl
  obtain ⟨v,hv,hvB,hRv,hmod⟩ := positive_residue (n:=n) hR (by omega) (hcop.pow_left b)
  have key : 2*(R*P) < n := by
    have haux := Nat.mul_le_mul_right P hBl.le
    nlinarith only [haux,hlo]
  have hvn : 2*v < n := by omega
  obtain ⟨s,hs⟩ := hRv
  obtain ⟨t,ht⟩ := hmod.dvd'
  have hpos : 0 < n-v := by omega
  have hs0 : 0 < s := by by_contra! hz; simp_all
  have ht0 : 0 < t := by by_contra! hz; simp_all
  have hsP : s ≤ P := Nat.le_of_mul_le_mul_left (hs ▸ hvB) hR
  have htP : t ≤ 2*P := by
    have hprod : P*t ≤ P*(2*P) := by
      calc P*t = n-v := ht.symm
           _ ≤ n := Nat.sub_le _ _
           _ ≤ P*(2*P) := by nlinarith only [hhi]
    exact Nat.le_of_mul_le_mul_left hprod (by omega)
  have hvpr : practical (2*v) := by
    rw [hs,←Nat.mul_assoc]
    exact mul_double (practical_base 1 b 3 (by decide) (by decide)) (by positivity) hs0 (by omega)
  have hnp : practical (n-v) := ht ▸ mul_double hpr (by omega) ht0 htP
  exact ⟨n-v,2*v,hpos,by omega,hnp,hvpr,by omega,hvn,by omega⟩

end SunHalfPractical

namespace SunHalfPractical

/-- Sun's A214841 positivity conjecture, after clearing the denominator. -/
theorem all {n : ℕ} (hn : 4 < n) :
    ∃ p q : ℕ, p < n ∧ q < n ∧ (0 < p ∧ PracticalComplements.practical p) ∧
      (0 < q ∧ PracticalComplements.practical q) ∧ 2*n=2*p+q := by
  have h : Rep n := by
    by_cases hs : n ≤ 9600
    · exact finite_base (by omega) hs
    · exact large (by omega)
  obtain ⟨p,q,hp,hq,hpp,hqq,hpn,hqn,he⟩ := h
  exact ⟨p,q,hpn,hqn,⟨hp,hpp⟩,⟨hq,hqq⟩,he⟩

end SunHalfPractical

#print axioms SunHalfPractical.all
