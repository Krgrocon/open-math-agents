import OMAReductions.R_oeis_a336431_R1_H1_R1_H2_R1

namespace HeptagonalWheel

structure Row where
  prime : Nat
  mask : Nat
  inverse : Nat
  deriving Repr

def bits (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => bits test k ||| (if test k then 1 <<< k else 0)

def repeatWord (p w : Nat) : Nat → Nat
  | 0 => w % (1 <<< p)
  | h+1 =>
    let prev := repeatWord p w h
    let width := p <<< h
    prev % (1 <<< width) ||| (prev <<< width)

def period (W : Nat) (row : Row) : Nat :=
  bits (fun i => !(row.mask.testBit ((W*i)%row.prime))) row.prime

def quotientStart (L W r : Nat) : Nat := (L+W-1-r)/W

def prepared (W h : Nat) (rows : List Row) : List (Row × Nat) :=
  rows.map fun row => (row,repeatWord row.prime (period W row) h)

def remaining (q w r : Nat) (rows : List (Row × Nat)) : Nat :=
  rows.foldl (fun word row =>
    word &&& (row.2 >>> ((q+row.1.inverse*r)%row.1.prime))) ((1 <<< w)-1)

def repairWord (W q r : Nat) (values : List Nat) : Nat :=
  values.foldl (fun word n =>
    if n%W=r ∧ q≤n/W then word ||| (1 <<< (n/W-q)) else word) 0

def rayCheck (L U W r : Nat) (wheel : List Row) (other : List (Row × Nat)) (fix : List Nat) : Bool :=
  wheel.any (fun row => row.mask.testBit (r%row.prime)) ||
    let q := quotientStart L W r
    let w := quotientStart U W r-q
    let left := remaining q w r other
    decide (left &&& repairWord W q r fix = left)

def check (L U W h : Nat) (wheel others : List Row) (fix : List Nat) : Bool :=
  let large := prepared W h others
  (List.range W).all fun r => rayCheck L U W r wheel large fix

end HeptagonalWheel

namespace HeptagonalAnnulus.LowJoin

abbrev Mask := Nat × Nat
abbrev Policy := Nat × Mask

structure Window where
  lower : Nat
  upper : Nat
  height : Nat
  early : List HeptagonalWheel.Row
  others : List HeptagonalWheel.Row
  repair : List Nat
  inner : Nat
  outer : Nat
  atlas : List Mask

def active (L : Nat) (rr : List Policy) : List Mask :=
  (rr.filter (fun r => decide (r.1 ≤ L))).map Prod.snd

def sources (w : Window) (rr : List Policy) (high : List Mask) : List Mask :=
  active w.lower rr ++ w.atlas ++ (if 9765625000 ≤ w.lower then high else [])

/-- The union of all bits supplied by sources with the given prime. -/
def merged (p : Nat) : List Mask → Nat
  | [] => 0
  | r::rs => if r.1 = p then r.2 ||| merged p rs else merged p rs

def incl (pool : List Mask) (r : HeptagonalWheel.Row) : Bool :=
  (r.mask &&& merged r.prime pool) == r.mask

def consistent (w : Window) (rr : List Policy) (high : List Mask) : Bool :=
  decide (w.lower < w.upper ∧ 5*w.inner^2 ≤ 2*w.lower ∧ 2*(w.upper-1) ≤ 5*w.outer^2) &&
    (w.early++w.others).all (incl (sources w rr high))

end HeptagonalAnnulus.LowJoin

namespace HeptagonalWheel

theorem bits_at (f : Nat → Bool) (k i : Nat) :
    (bits f k).testBit i = (decide (i<k) && f i) := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    by_cases e : i=k
    · subst i
      cases v : f k <;> simp [bits,v,ih,Nat.one_shiftLeft,Nat.testBit_two_pow]
    · have le : (i<k+1) ↔ i<k := by omega
      cases v : f k <;> simp [bits,v,ih,Nat.one_shiftLeft,Nat.testBit_two_pow,Ne.symm e,le]

theorem repeat_at (p w h i : Nat) (hi : i < p*2^h) :
    (repeatWord p w h).testBit i = w.testBit (i%p) := by
  induction h generalizing i with
  | zero =>
    have hh : i<p := by simpa using hi
    simp [repeatWord,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,hh,Nat.mod_eq_of_lt hh]
  | succ h ih =>
    let K := p <<< h
    have hk : K = p*2^h := Nat.shiftLeft_eq _ _
    have hu : i < K+K := by
      simpa only [hk,pow_succ,Nat.mul_assoc,Nat.mul_two,Nat.mul_add] using hi
    change ((repeatWord p w h % (1 <<< K)) ||| (repeatWord p w h <<< K)).testBit i = _
    rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases hl : i<K
    · simpa [hl,show ¬ (K ≤ i) from (by omega)] using ih i (by omega)
    · have he : i-K+K=i := by omega
      have hmod : (i-K)%p=i%p := by
        conv_rhs => rw [←he, Nat.add_mod, hk]
        simp [hk]
      simp only [hl,decide_false,Bool.false_and,show K ≤ i from (by omega),decide_true,Bool.true_and,Bool.false_or]
      rw [ih (i-K) (by omega),hmod]

theorem period_at (W : Nat) (s : Row) (k : Nat) (hk : k<s.prime) :
    (period W s).testBit k = !(s.mask.testBit ((W*k)%s.prime)) := by
  simp [period,bits_at,hk]

theorem fold_keeps {α : Type} (get : α → Nat) (xs : List α) (s i : Nat)
    (first : s.testBit i=true) (every : ∀ x∈xs, (get x).testBit i=true) :
    (xs.foldl (fun w x => w &&& get x) s).testBit i=true := by
  induction xs generalizing s with
  | nil => exact first
  | cons x xs ih =>
    exact ih _ (by simp [Nat.testBit_and,first,every x (by simp)])
      (fun y hy => every y (by simp [hy]))

theorem repairs_sound {W q r i : Nat} {xs : List Nat}
    (hit : (repairWord W q r xs).testBit i=true) :
    ∃ n∈xs, n%W=r ∧ q≤n/W ∧ n/W-q=i := by
  let f := fun (word n : Nat) =>
    if n%W=r ∧ q≤n/W then word ||| (1 <<< (n/W-q)) else word
  have aux (ys : List Nat) (w : Nat) (h : (ys.foldl f w).testBit i=true) :
      w.testBit i=true ∨ ∃ n∈ys, n%W=r ∧ q≤n/W ∧ n/W-q=i := by
    induction ys generalizing w with
    | nil => exact Or.inl h
    | cons y ys ih =>
      rcases ih _ h with prev|⟨n,hn,mod,d,tag⟩
      · by_cases he : y%W=r ∧ q≤y/W
        · have opt : w.testBit i=true ∨ y/W-q=i := by
            simpa [f,he,Nat.one_shiftLeft,Nat.testBit_or,Nat.testBit_two_pow] using prev
          exact opt.imp_right fun hh => ⟨y,by simp,he.1,he.2,hh⟩
        · exact Or.inl (by simpa [f,he] using prev)
      · exact Or.inr ⟨n,by simp [hn],mod,d,tag⟩
  exact (aux xs 0 hit).resolve_left (by simp)

end HeptagonalWheel

namespace HeptagonalWheel

def arithmeticOK (L U W h : Nat) (wheel others : List Row) : Bool :=
  decide (0<W) && wheel.all (fun s => decide (s.prime ∣ W)) &&
    others.all (fun s => decide (0<s.prime ∧ (W*s.inverse)%s.prime=1%s.prime ∧
      U/W-L/W+1+s.prime ≤ s.prime*2^h))

private theorem quotient_bounds {L U W n : Nat} (hW : 0<W) (hl : L≤n) (hu : n<U) :
    L/W ≤ quotientStart L W (n%W) ∧ quotientStart L W (n%W) ≤ n/W ∧
    n/W < quotientStart U W (n%W) := by
  have hr := Nat.mod_lt n hW
  have split := Nat.mod_add_div n W
  unfold quotientStart
  refine ⟨Nat.div_le_div_right (by omega),?_,?_⟩
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hW).2
    rw [Nat.succ_mul,Nat.mul_comm (n/W) W]
    omega
  · apply (Nat.le_div_iff_mul_le hW).2
    rw [Nat.succ_mul,Nat.mul_comm (n/W) W]
    omega

private theorem projected {p W inv r q i n : Nat} (inverse : W*inv ≡ 1 [MOD p])
    (value : W*(q+i)+r=n) :
    W*((q+inv*r)%p+i) ≡ n [MOD p] := by
  calc
    _ ≡ W*((q+inv*r)+i) [MOD p] := ((Nat.mod_modEq _ _).add_right i).mul_left W
    _ = W*(q+i)+(W*inv)*r := by ring
    _ ≡ W*(q+i)+1*r [MOD p] := (inverse.mul_right r).add_left _
    _ = n := by simpa using value

theorem check_sound {L U W h n : Nat} {wheel others : List Row} {fix : List Nat}
    (ar : arithmeticOK L U W h wheel others = true)
    (checked : check L U W h wheel others fix = true) (hl : L≤n) (hu : n<U)
    (earlyMiss : ∀ s∈wheel, s.mask.testBit (n%s.prime)=false)
    (lateMiss : ∀ s∈others, s.mask.testBit (n%s.prime)=false) : n∈fix := by
  obtain ⟨early,late⟩ := Bool.and_eq_true_iff.mp ar
  obtain ⟨wp,pr⟩ := Bool.and_eq_true_iff.mp early
  have hw : 0<W := of_decide_eq_true wp
  let r := n%W
  let q := quotientStart L W r
  let i := n/W-q
  let width := quotientStart U W r-q
  let more := prepared W h others
  have hr : r<W := Nat.mod_lt _ hw
  obtain ⟨lowq,hq,upq⟩ := quotient_bounds hw hl hu
  change L/W ≤ q at lowq
  change q ≤ n/W at hq
  change n/W < quotientStart U W r at upq
  have hi : i<width := by dsimp [i,width]; omega
  have eq : q+i=n/W := by dsimp [i]; omega
  have nv : W*(q+i)+r=n := by rw [eq,Nat.add_comm]; exact Nat.mod_add_div _ _
  have row := List.all_eq_true.mp checked r (List.mem_range.2 hr)
  have miss : wheel.any (fun s => s.mask.testBit (r%s.prime))=false := by
    apply Bool.eq_false_iff.2
    intro e
    obtain ⟨s,hs,hit⟩ := List.any_eq_true.mp e
    have d : s.prime∣W := of_decide_eq_true (List.all_eq_true.mp pr s hs)
    have same : r%s.prime=n%s.prime := (Nat.mod_modEq n W).of_dvd d
    rw [same,earlyMiss _ hs] at hit
    contradiction
  change (wheel.any (fun s => s.mask.testBit (r%s.prime)) ||
    decide (remaining q width r more &&& repairWord W q r fix = remaining q width r more))=true at row
  rw [miss] at row
  have contained : remaining q width r more &&& repairWord W q r fix=remaining q width r more :=
    of_decide_eq_true row
  have survivor : (remaining q width r more).testBit i=true := by
    apply fold_keeps
    · simp [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hi]
    · intro x hx
      obtain ⟨s,hs,rfl⟩ := List.mem_map.1 (show x∈prepared W h others from hx)
      have prop : 0<s.prime ∧ (W*s.inverse)%s.prime=1%s.prime ∧
          U/W-L/W+1+s.prime ≤ s.prime*2^h := of_decide_eq_true (List.all_eq_true.mp late s hs)
      let offset := (q+s.inverse*r)%s.prime
      have lt := Nat.mod_lt (q+s.inverse*r) prop.1
      have hnU : n/W≤U/W := Nat.div_le_div_right (by omega)
      have cap : offset+i<s.prime*2^h := by
        dsimp [offset,i]; obtain ⟨_,_,cap⟩:=prop; omega
      have congr := projected (p:=s.prime) (inv:=s.inverse) prop.2.1 nv
      change ((repeatWord s.prime (period W s) h) >>> offset).testBit i=true
      rw [Nat.testBit_shiftRight,repeat_at _ _ _ _ cap,period_at _ _ _ (Nat.mod_lt _ prop.1)]
      have inner : (W*((offset+i)%s.prime))%s.prime=n%s.prime :=
        (((Nat.mod_modEq (offset+i) s.prime).mul_left W).trans congr)
      simp [inner,lateMiss _ hs]
  have fixed := congrArg (fun v : Nat => v.testBit i) contained
  simp only [Nat.testBit_and,survivor,Bool.true_and] at fixed
  obtain ⟨v,hv,vr,vq,vi⟩ := repairs_sound fixed
  have qeq : v/W=n/W := by omega
  have unique := Nat.mod_add_div v W
  rw [vr,qeq,←eq,Nat.add_comm,nv] at unique
  simpa only [unique] using hv

end HeptagonalWheel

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

theorem two_selected {lo hi p h n r A F j : ℕ} {w : ℤ} (hlo : 0 < lo)
    (cop : IsCoprime (10:ℤ) (p:ℤ)) (square : (p:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hdiv : (p:ℤ) ∣ ((2^h:ℕ):ℤ)*(r:ℤ)+w)
    (hj : (p:ℤ) ∣ 5*((2*(2^A*5^F):ℕ):ℤ)*(j:ℤ)-(r:ℤ))
    (cover : ∀ x : ℝ, BankArc lo hi (2^A*5^F*p) x ∨
      BankArc lo hi (2^A*5^F*p) (x+((2*(2^A*5^F)*j:ℕ):ℝ)))
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) : TwoPractical n := by
  let s : ℕ := 2^h
  have hs : 0 < s := by dsimp [s]; positivity
  have h10 : IsCoprime ((2:ℤ)*5) (p:ℤ) := by norm_num; exact cop
  obtain ⟨h2,h5⟩ := IsCoprime.mul_left_iff.mp h10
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
      dsimp [M]; push_cast; field_simp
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

/-- With no dyadic dilatation, the normalized phase can itself supply the discriminant root. -/
theorem two_in_local_bank {fuel lo hi p u v a b inv mask r n : ℕ}
    (hlo : 0 < lo) (hp : p.Prime) (cop : IsCoprime (10:ℤ) (p:ℤ))
    (checked : maskCheck fuel lo hi p u v a b inv mask = true)
    (hr : r<p) (enabled : mask.testBit r = true)
    (shift : (p:ℤ) ∣ 5*(corePeriod u v a b:ℤ)*((r*inv%p:ℕ):ℤ)-(r:ℤ))
    (square : (p:ℤ) ∣ (r:ℤ)^2-(40*(n:ℤ)+9))
    (low : 5*lo^2 ≤ 2*n) (high : 2*n ≤ 5*hi^2) : TwoPractical n := by
  apply two_selected (h:=0) (r:=r) (A:=u+a) (F:=v+b) (j:=r*inv%p) (w:=-(r:ℤ)) hlo cop
  · simpa using square
  · simp
  · exact shift
  · simpa only [phaseDelta,corePeriod,master,Int.cast_natCast] using
      maskCheck_sound hp checked hr enabled
  · simpa using low
  · simpa using high

end HeptagonalAnnulus.PrimeFormal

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

/-- Every marked input residue gives two representations throughout the closed radial band. -/
def LocalSafe (lo hi : ℕ) (row : ℕ × ℕ) : Prop :=
  ∀ n : ℕ, 5*lo^2 ≤ 2*n → 2*n ≤ 5*hi^2 → hitAt row n = true → TwoPractical n

/-- One byte per input residue. No condition is imposed on unmarked residues. -/
def localRoot (roots t : ℕ) : ℕ := (roots >>> (8*t)) % 256

def localRootCheck (p mask roots : ℕ) (enabled : ℕ → Bool) : Bool :=
  (List.range p).all fun t =>
    let r := localRoot roots t
    !mask.testBit t || (decide (r<p) &&
      decide ((p:ℤ) ∣ (r:ℤ)^2-(40*(t:ℤ)+9)) && enabled r)

private theorem localRootCheck_sound {p mask roots n : ℕ} {enabled : ℕ → Bool}
    (hp : 0 < p) (h : localRootCheck p mask roots enabled = true)
    (hit : hitAt (p,mask) n = true) :
    ∃ r < p, ((p:ℤ) ∣ (r:ℤ)^2-(40*(n:ℤ)+9)) ∧ enabled r = true := by
  let t := n%p
  let r := localRoot roots t
  have hm : mask.testBit t = true := hit
  have row := List.all_eq_true.mp h t (List.mem_range.mpr (Nat.mod_lt n hp))
  change (!mask.testBit t || (decide (r<p) &&
      decide ((p:ℤ) ∣ (r:ℤ)^2-(40*(t:ℤ)+9)) && enabled r)) = true at row
  rw [hm] at row
  have ok : (r<p ∧ (p:ℤ) ∣ (r:ℤ)^2-(40*(t:ℤ)+9)) ∧ enabled r = true := by
    simpa only [Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] using row
  obtain ⟨d,hd⟩ := ok.1.2
  have rel : (t:ℤ)+(p:ℤ)*((n/p:ℕ):ℤ)=(n:ℤ) := by exact_mod_cast Nat.mod_add_div n p
  refine ⟨r,ok.1.1,⟨d-40*((n/p:ℕ):ℤ),?_⟩,ok.2⟩
  linear_combination hd-40*rel.symm

def localOneCheck (fuel lo hi p u v a b mask roots : ℕ) : Bool :=
  bankCheck fuel lo hi p u v a b && localRootCheck p mask roots (fun _ => true)

theorem localOneCheck_sound {fuel lo hi p u v a b mask roots : ℕ}
    (hlo : 0 < lo) (hp : p.Prime) (cop : IsCoprime (10:ℤ) (p:ℤ))
    (h : localOneCheck fuel lo hi p u v a b mask roots = true) : LocalSafe lo hi (p,mask) := by
  intro n low high hit
  obtain ⟨bank,table⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r,_,square,_⟩ := localRootCheck_sound hp.pos table hit
  apply one_prime_two (h:=0) (A:=u+a) (F:=v+b) hlo cop square
  · exact bankCheck_sound (u:=u) (v:=v) (a:=a) (b:=b) hp bank
  · simpa using low
  · simpa using high

def localPairedCheck (lo hi p mask roots : ℕ) (ss : List PhaseBank) : Bool :=
  ss.all (fun s => maskCheck s.fuel lo hi p s.u s.v s.a s.b s.inv s.mask) &&
    localRootCheck p mask roots (fun r => ss.any (accepts p r))

theorem localPairedCheck_sound {lo hi p mask roots : ℕ} {ss : List PhaseBank}
    (hlo : 0 < lo) (hp : p.Prime) (cop : IsCoprime (10:ℤ) (p:ℤ))
    (h : localPairedCheck lo hi p mask roots ss = true) : LocalSafe lo hi (p,mask) := by
  intro n low high hit
  obtain ⟨banks,table⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨r,hr,square,choose⟩ := localRootCheck_sound hp.pos table hit
  obtain ⟨s,hmem,ha⟩ := List.any_eq_true.mp choose
  have params := Bool.and_eq_true_iff.mp ha
  exact two_in_local_bank hlo hp cop (List.all_eq_true.mp banks s hmem)
    hr params.1 (of_decide_eq_true params.2) square low high

end HeptagonalAnnulus.PrimeFormal

namespace HeptagonalAnnulus.LowResiduals

/-- The final positive factor must reproduce the entire complement exactly. -/
def finish (t m : Nat) : Bool :=
  let v := t/m
  decide (0 < v ∧ v ≤ 2*m ∧ t = m*v)

/-- Read seven-bit positive factors, least significant first. -/
def walk : Nat → Nat → Nat → Nat → Bool
  | 0, t, m, code => (code == 0) && finish t m
  | d+1, t, m, code =>
    if code = 0 then finish t m else
      let v := code % 128
      decide (0 < v ∧ v ≤ 2*m) && walk d t (m*v) (code/128)

def signedIndex (w : Nat) : Int :=
  let c := w % 1048576
  if c%2 = 0 then -((c/2 : Nat) : Int) else (((c+1)/2 : Nat) : Int)

def single (n w : Nat) : Bool :=
  let k := signedIndex w
  let h := k*(5*k-3)/2
  let t := ((n : Int)-h).toNat
  let code := w/1048576
  decide ((n : Int) = (t : Int) + h) && walk 24 t (2^(code%64)) (code/64)

def number (r : Nat) : Nat := r % 17179869184
def left (r : Nat) : Nat := r / 17179869184 % 0x100000000000000000000000000000000
def right (r : Nat) : Nat := r / 17179869184 / 0x100000000000000000000000000000000

def checkRow (r : Nat) : Bool :=
  decide (signedIndex (left r) ≠ signedIndex (right r)) &&
    (single (number r) (left r) && single (number r) (right r))

end HeptagonalAnnulus.LowResiduals

namespace HeptagonalAnnulus.Joined

/-- The common period of the two roots, with at least one factor of two. -/
def period (a b : ℕ) : ℤ := 2^(a+1)*(5:ℤ)^b

theorem period_pos (a b : ℕ) : 0 < period a b := by unfold period; positivity

theorem period_five (a b : ℕ) : period a (b+1)=5*period a b := by
  unfold period; rw [pow_succ 5]; ring

theorem two_dvd_period (a b : ℕ) : 2 ∣ period a b := by
  refine ⟨(2:ℤ)^a*5^b,?_⟩; unfold period; rw [pow_succ]; ring

theorem residual_modEq (n : ℕ) {w x y : ℤ} (h : x ≡ y [ZMOD w]) :
    residual n x ≡ residual n y [ZMOD w] :=
  Int.ModEq.rfl.sub (h.mul ((h.mul_left 5).sub Int.ModEq.rfl))

/-- Representatives of opposite parity, both roots of the actual input polynomial. -/
structure Pair (n a b : ℕ) (x y : ℤ) : Prop where
  xlo : 0 ≤ x
  xhi : x < period a b
  ylo : 0 ≤ y
  yhi : y < period a b
  parity : x%2≠y%2
  xroot : period a b ∣ residual n x
  yroot : period a b ∣ residual n y

private theorem phase (n a b : ℕ) (e : Fin 2) :
    ∃ x : ℤ, 0≤x ∧ x<period a b ∧ x%2=e.val ∧ period a b ∣ residual n x := by
  let m := 2^a*5^b
  have conv : ((2*m:ℕ):ℤ)=period a b := by dsimp [m,period]; rw [pow_succ]; ring
  obtain ⟨k,hk,_,_,hd⟩ := centered_roots n a b m rfl e
  rw [conv] at hd
  let z := k%period a b
  have hc : z ≡ k [ZMOD period a b] := Int.mod_modEq _ _
  exact ⟨z,Int.emod_nonneg _ (period_pos a b).ne',Int.emod_lt_of_pos _ (period_pos a b),
    (hc.of_dvd (two_dvd_period a b)).eq.trans hk,
    (residual_modEq n hc).dvd_iff.2 ((dvd_mul_left (period a b) 2).trans hd)⟩

theorem exists_pair (n a b : ℕ) : ∃ x y, Pair n a b x y := by
  obtain ⟨x,hx0,hxp,hxe,hxr⟩ := phase n a b 0
  obtain ⟨y,hy0,hyp,hye,hyr⟩ := phase n a b 1
  refine ⟨x,y,hx0,hxp,hy0,hyp,?_,hxr,hyr⟩
  change x%2=0 at hxe
  change y%2=1 at hye
  omega

theorem Pair.swap {n a b : ℕ} {x y : ℤ} (H : Pair n a b x y) : Pair n a b y x :=
  ⟨H.ylo,H.yhi,H.xlo,H.xhi,H.parity.symm,H.yroot,H.xroot⟩

/-- The two equations used to enumerate the diagonal, with no primality oracle. -/
theorem Pair.diagonal {n a b : ℕ} {x y : ℤ} (H : Pair n a b x y) :
    (2:ℤ)^(a+1) ∣ 5*(x+y)-3 ∧ (5:ℤ)^b ∣ 2*x-(x+y) := by
  have hd : period a b ∣ (x-y)*(5*(x+y)-3) := by
    rw [show (x-y)*(5*(x+y)-3)=residual n y-residual n x by unfold residual; ring]
    exact dvd_sub H.yroot H.xroot
  have cop2 : IsCoprime (2:ℤ) (x-y) := by
    refine ⟨-((x-y)/2),1,?_⟩
    have hp := H.parity
    omega
  have cop5 : IsCoprime (5:ℤ) (5*(x+y)-3) := ⟨2-3*(x+y),3,by ring⟩
  have p2 : (2:ℤ)^(a+1) ∣ period a b := dvd_mul_right _ _
  have p5 : (5:ℤ)^b ∣ period a b := dvd_mul_left _ _
  refine ⟨cop2.pow_left.dvd_of_dvd_mul_left (p2.trans hd),?_⟩
  rw [show 2*x-(x+y)=x-y by ring]
  exact cop5.pow_left.dvd_of_dvd_mul_right (p5.trans hd)

/-- Reducing the longer representatives gives the preceding CRT branch. -/
theorem Pair.reduce_five {n a b : ℕ} {X Y : ℤ} (H : Pair n a (b+1) X Y) :
    Pair n a b (X%period a b) (Y%period a b) := by
  let P := period a b
  have hpos : 0<P := period_pos a b
  have hd : P ∣ period a (b+1) := by rw [period_five]; exact dvd_mul_left _ _
  have hx : X%P ≡ X [ZMOD P] := Int.mod_modEq _ _
  have hy : Y%P ≡ Y [ZMOD P] := Int.mod_modEq _ _
  exact ⟨Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos,Int.emod_nonneg _ hpos.ne',
    Int.emod_lt_of_pos _ hpos,by
      change (X%P)%2≠(Y%P)%2
      rw [(hx.of_dvd (two_dvd_period a b)).eq,(hy.of_dvd (two_dvd_period a b)).eq]
      exact H.parity,
    (residual_modEq n hx).dvd_iff.2 (hd.trans H.xroot),
    (residual_modEq n hy).dvd_iff.2 (hd.trans H.yroot)⟩

theorem bounded_lift {P X : ℤ} (hp : 0<P) (lo : 0≤X) (hi : X<5*P) :
    ∃ idx : ℤ, 0 ≤ idx ∧ idx < 5 ∧ X = X % P + idx * P := by
  exact ⟨X/P,Int.ediv_nonneg lo hp.le,(Int.ediv_lt_iff_lt_mul hp).2 hi,
    by rw [mul_comm (X/P) P,Int.emod_add_mul_ediv]⟩

theorem Pair.lift_indices {n a b : ℕ} {X Y : ℤ} (H : Pair n a (b+1) X Y) :
    let P := period a b
    ∃ idx jdx : ℤ, 0 ≤ idx ∧ idx < 5 ∧ 0 ≤ jdx ∧ jdx < 5 ∧ X = X % P + idx * P ∧
      Y = Y % P + jdx * P ∧ X + Y = (X%P + Y%P) + (idx+jdx)*P := by
  let P := period a b
  obtain ⟨i,hi,hi5,hx⟩:=bounded_lift (period_pos a b) H.xlo (period_five a b ▸ H.xhi)
  obtain ⟨j,hj,hj5,hy⟩:=bounded_lift (period_pos a b) H.ylo (period_five a b ▸ H.yhi)
  refine ⟨i,j,hi,hi5,hj,hj5,hx,hy,?_⟩
  linear_combination hx+hy

/-- The final ordinary arithmetic progression in the finite checker. -/
theorem input_modEq {n : ℕ} {M z : ℤ} (h : 2*M ∣ residual n z) :
    (n:ℤ) ≡ G z [ZMOD M] := by
  obtain ⟨s,hs⟩:=h
  have he : z*(5*z-3)=2*((n:ℤ)-M*s) := by unfold residual at hs; linarith
  unfold G
  rw [he,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ)≠0)]
  exact Int.modEq_iff_dvd.2 ⟨-s,by ring⟩

end HeptagonalAnnulus.Joined

namespace HeptagonalAnnulus.Joined

theorem two_of_indices {n : ℕ} {x y : ℤ} (hne : x≠y) (hx : witness n x) (hy : witness n y) :
    TwoPractical n := by
  obtain ⟨t,ht,pt,ex⟩:=hx
  obtain ⟨u,hu,pu,ey⟩:=hy
  refine ⟨x,y,t,u,hne,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hne (G_injective (by omega))

/-- Numeric depth tables need only these two lower bounds outside their retained holes. -/
structure BankSound (n : ℕ) (P : ℤ) (zero one : ℤ → Prop) : Prop where
  one_hit {z : ℤ} : 0≤z → z<P → P ∣ residual n z → ¬zero z →
    ∃ k : ℤ, k%2=z%2 ∧ witness n k
  two_hits {z : ℤ} : 0≤z → z<P → P ∣ residual n z → ¬one z → TwoPractical n

def viable (zero one : ℤ → Prop) (x y : ℤ) : Prop :=
  (zero x ∧ one y) ∨ (one x ∧ zero y)

theorem viable_comm {z o : ℤ → Prop} {x y : ℤ} : viable z o x y ↔ viable z o y x := by
  unfold viable; tauto

/-- Every failing pair occurs in at least one of the two orientations checked in code. -/
theorem BankSound.low_pair {n : ℕ} {P x y : ℤ} {zero one : ℤ→Prop}
    (cert : BankSound n P zero one) (hn : ¬TwoPractical n) (hx : 0≤x) (hx' : x<P)
    (hy : 0≤y) (hy' : y<P) (hrx : P∣residual n x) (hry : P∣residual n y)
    (parity : x%2≠y%2) : viable zero one x y := by
  classical
  have ox : one x := Classical.byContradiction fun h => hn (cert.two_hits hx hx' hrx h)
  have oy : one y := Classical.byContradiction fun h => hn (cert.two_hits hy hy' hry h)
  by_cases zx : zero x
  · exact Or.inl ⟨zx,oy⟩
  refine Or.inr ⟨ox,?_⟩
  by_contra zy
  obtain ⟨k,pk,wk⟩:=cert.one_hit hx hx' hrx zx
  obtain ⟨j,pj,wj⟩:=cert.one_hit hy hy' hry zy
  exact hn (two_of_indices (by rintro rfl; exact parity (pk.symm.trans pj)) wk wj)

/-- A bank period dividing the common period tests the reduced representatives. -/
theorem BankSound.project {n a b : ℕ} {x y P : ℤ} {z o : ℤ→Prop}
    (cert : BankSound n P z o) (hn : ¬TwoPractical n) (H : Pair n a b x y)
    (hp : 0<P) (even : 2∣P) (div : P∣period a b) : viable z o (x%P) (y%P) := by
  have cx:=Int.mod_modEq x P
  have cy:=Int.mod_modEq y P
  apply cert.low_pair hn (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
    ((residual_modEq n cx).dvd_iff.2 (div.trans H.xroot))
    ((residual_modEq n cy).dvd_iff.2 (div.trans H.yroot))
  simpa only [(cx.of_dvd even).eq,(cy.of_dvd even).eq] using H.parity

theorem BankSound.two_of_no_holes {n a b : ℕ} {zero one : ℤ→Prop}
    (cert : BankSound n (period a b) zero one)
    (nohole : ∀ z : ℤ, ¬zero z) : TwoPractical n := by
  obtain ⟨x,y,H⟩ := exists_pair n a b
  by_contra contrary
  rcases cert.low_pair contrary H.xlo H.xhi H.ylo H.yhi H.xroot H.yroot H.parity with h|h
  · exact nohole x h.1
  · exact nohole y h.2

/-- A coordinate and the sum of the two coordinates identify a point on one diagonal. -/
abbrev Lines := Set (ℤ × ℤ)

def Captures (n a b : ℕ) (S : Lines) : Prop :=
  ∀ x y, Pair n a b x y → (x,x+y) ∈ S ∨ (y,x+y) ∈ S

theorem Captures.mono {n a b : ℕ} {S U : Lines} (c : Captures n a b S) (h : S⊆U) :
    Captures n a b U := fun x y p => (c x y p).imp (fun v=>h v) (fun v=>h v)

def starts (a b : ℕ) (z o : ℤ→Prop) : Lines := {v |
  0≤v.1 ∧ v.1<period a b ∧ 0≤v.2-v.1 ∧ v.2-v.1<period a b ∧
  (2:ℤ)^(a+1) ∣ 5*v.2-3 ∧ (5:ℤ)^b ∣ 2*v.1-v.2 ∧ z v.1 ∧ o (v.2-v.1)}

theorem starts_capture {n a b : ℕ} {z o : ℤ→Prop} (cert : BankSound n (period a b) z o)
    (hn : ¬TwoPractical n) : Captures n a b (starts a b z o) := by
  have orient (x y : ℤ) (H : Pair n a b x y) (hx : z x) (hy : o y) :
      (x,x+y)∈starts a b z o := by
    change 0≤x ∧ x<_ ∧ 0≤x+y-x ∧ x+y-x<_ ∧ _
    rw [add_sub_cancel_left]
    exact ⟨H.xlo,H.xhi,H.ylo,H.yhi,H.diagonal.1,H.diagonal.2,hx,hy⟩
  intro x y H
  obtain h|h := cert.low_pair hn H.xlo H.xhi H.ylo H.yhi H.xroot H.yroot H.parity
  · exact Or.inl (orient x y H h.1 h.2)
  · exact Or.inr (by simpa only [add_comm y x] using orient y x H.swap h.2 h.1)

def liftLines (a b : ℕ) (S : Lines) (guard : ℤ→ℤ→Prop) : Lines := {v |
  ∃ w ∈ S, ∃ idx jdx : ℤ, 0 ≤ idx ∧ idx < 5 ∧ 0 ≤ jdx ∧ jdx < 5 ∧
    v.1=w.1+idx*period a b ∧ v.2=w.2+(idx+jdx)*period a b ∧
    (5:ℤ)^(b+1)∣2*v.1-v.2 ∧ guard v.1 (v.2-v.1)}

theorem lift_capture {n a b : ℕ} {S : Lines} {guard : ℤ→ℤ→Prop}
    (old : Captures n a b S) (keep : ∀ x y, Pair n a (b+1) x y → guard x y) :
    Captures n a (b+1) (liftLines a b S guard) := by
  have orient (x y : ℤ) (H : Pair n a (b+1) x y)
      (hw : (x%period a b,x%period a b+y%period a b)∈S) :
      (x,x+y) ∈ liftLines a b S guard := by
    obtain ⟨i,j,hi,hi5,hj,hj5,hx,_,hc⟩:=H.lift_indices
    refine ⟨_,hw,i,j,hi,hi5,hj,hj5,hx,hc,H.diagonal.2,?_⟩
    simpa only [add_sub_cancel_left] using keep x y H
  intro x y H
  obtain h|h:=old _ _ H.reduce_five
  · exact Or.inl (orient x y H h)
  · have hh := orient y x H.swap (by simpa only [add_comm (y%period a b) (x%period a b)] using h)
    exact Or.inr (by simpa only [add_comm y x] using hh)

/-- A numerical table only has to check the ordinary integer progressions on its surviving lines. -/
theorem captured_progression {n a b : ℕ} {S : Lines} (c : Captures n a b S) :
    ∃ x C : ℤ, (x,C)∈S ∧ (n:ℤ) ≡ G x [ZMOD (2:ℤ)^a*5^b] := by
  obtain ⟨x,y,H⟩:=exists_pair n a b
  have h : period a b = 2*((2:ℤ)^a*5^b) := by unfold period; rw [pow_succ]; ring
  rcases c x y H with hx|hy
  · exact ⟨x,_,hx,input_modEq (h ▸ H.xroot)⟩
  · exact ⟨y,_,hy,input_modEq (h ▸ H.yroot)⟩

end HeptagonalAnnulus.Joined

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

namespace HeptagonalAnnulus.LowResiduals

open PracticalComplements

private theorem finish_sound {t m : ℕ} (hp : practical m) (hm : 0 < m)
    (h : finish t m = true) : 0 < t ∧ practical t := by
  simp only [finish, decide_eq_true_eq] at h
  have p := PracticalTriples.mul_double hp hm h.1 h.2.1
  exact h.2.2.symm ▸ And.intro (Nat.mul_pos hm h.1) p

private theorem walk_sound (d : ℕ) {t m c : ℕ} (hp : practical m) (hm : 0 < m)
    (h : walk d t m c = true) : 0 < t ∧ practical t := by
  induction d generalizing m c with
  | zero =>
    simp only [walk, Bool.and_eq_true] at h
    exact finish_sound hp hm h.2
  | succ d ih =>
    by_cases hc : c = 0
    · exact finish_sound hp hm (by simpa only [walk,if_pos hc] using h)
    · simp only [walk,if_neg hc,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ih (PracticalTriples.mul_double hp hm h.1.1 h.1.2) (Nat.mul_pos hm h.1.1) h.2

private theorem single_sound {n w : ℕ} (h : single n w = true) : witness n (signedIndex w) := by
  simp only [single, Bool.and_eq_true, decide_eq_true_eq] at h
  have pow_practical (e : ℕ) : practical (2^e) := by
    have hpos : 0 < 2^e := pow_pos (by decide) _
    simpa using practical_base e 0 2 Nat.prime_two (by omega)
  obtain ⟨ht,pt⟩ := walk_sound 24 (pow_practical _) (pow_pos (by decide) _) h.2
  exact ⟨_,ht,pt,h.1⟩


theorem row_two {rs : List Nat} (h : rs.all checkRow = true) {n : ℕ}
    (mem : n ∈ rs.map number) : TwoPractical n := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  have ok := List.all_eq_true.mp h r hr
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Joined.two_of_indices ok.1 (single_sound ok.2.1) (single_sound ok.2.2)

end HeptagonalAnnulus.LowResiduals

namespace HeptagonalAnnulus.CompactRange
open LowJoin PrimeFormal

def PolicySound (s : Policy) : Prop :=
  ∀ n : ℕ, s.1 ≤ n → hitAt s.2 n = true → TwoPractical n

theorem policy_nil : ∀ s ∈ ([] : List Policy), PolicySound s := by simp

theorem policy_cons {s : Policy} {ss : List Policy} (h : PolicySound s)
    (hs : ∀ x ∈ ss, PolicySound x) : ∀ x ∈ s::ss, PolicySound x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hm
  · exact h
  · exact hs _ hm

theorem policy_of_table {T p mask : ℕ} {paired : Bool} {roots : List ℕ} (hp : 0 < p)
    (ok : checkTable p mask paired roots = true)
    (solve : ∀ (n : ℕ) (w : ℤ), (p:ℤ) ∣ w^2-(40*(n:ℤ)+9) →
      (paired = true → ¬ (p:ℤ) ∣ w) → T ≤ n → TwoPractical n) : PolicySound (T,p,mask) := by
  intro n hn hit
  let a := n%p
  have ha : a < p := Nat.mod_lt _ hp
  have hm : mask.testBit a = true := hit
  let w : ℤ := (roots[a]?.getD 0 : ℕ)
  have row := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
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

private theorem merged_bit {p i : ℕ} (ss : List Mask) (h : (merged p ss).testBit i = true) :
    ∃ r ∈ ss, r.1 = p ∧ r.2.testBit i = true := by
  induction ss with
  | nil => simp [merged] at h
  | cons r rs ih =>
    by_cases he : r.1 = p
    · simp only [merged,if_pos he,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨r,List.mem_cons_self,he,h⟩
      · obtain ⟨v,hv,hw⟩ := ih h
        exact ⟨v,List.mem_cons_of_mem _ hv,hw⟩
    · obtain ⟨v,hv,hw⟩ := ih (by simpa [merged,he] using h)
      exact ⟨v,List.mem_cons_of_mem _ hv,hw⟩

private theorem find_source {ss : List Mask} {r : HeptagonalWheel.Row} {n : ℕ}
    (ok : incl ss r = true) (hit : r.mask.testBit (n%r.prime) = true) :
    ∃ a ∈ ss, hitAt a n = true := by
  have eq : r.mask &&& merged r.prime ss = r.mask := beq_iff_eq.mp ok
  have bits := congrArg (fun v : ℕ => v.testBit (n%r.prime)) eq
  simp only [Nat.testBit_and,hit,Bool.true_and] at bits
  obtain ⟨a,ha,eq',hb⟩ := merged_bit ss bits
  exact ⟨a,ha,by simpa only [hitAt,eq'] using hb⟩

theorem row_hit_two {w : Window} {policies : List Policy} {highMasks : List Mask}
    (consistentWindow : consistent w policies highMasks = true)
    (early : ∀ s ∈ policies, PolicySound s)
    (atlas : ∀ r ∈ w.atlas, LocalSafe w.inner w.outer r)
    (high : safeRows highMasks) {n : ℕ} (low : w.lower ≤ n) (upper : n < w.upper)
    {r : HeptagonalWheel.Row} (mem : r ∈ w.early++w.others)
    (matched : r.mask.testBit (n%r.prime) = true) : TwoPractical n := by
  have consist := consistentWindow
  simp only [consistent,Bool.and_eq_true,decide_eq_true_eq] at consist
  obtain ⟨a,ha,ah⟩ := find_source (List.all_eq_true.mp consist.2 r mem) matched
  simp only [sources,List.mem_append] at ha
  rcases ha with (ha|ha)|ha
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hr,hb⟩ := List.mem_filter.mp hu
    exact early u hr n ((of_decide_eq_true hb).trans low) ah
  · have low' := consist.1.2.1
    have upper' := consist.1.2.2
    exact atlas _ ha n (by omega) (by omega) ah
  · by_cases e : 9765625000 ≤ w.lower
    · have h' : a ∈ highMasks := by simpa [e] using ha
      exact high a h' n (e.trans low) ah
    · simp [e] at ha


def Interval (L U : ℕ) : Prop := ∀ n, L ≤ n → n < U → TwoPractical n

theorem join {L M U : ℕ} (left : Interval L M) (right : Interval M U) : Interval L U := by
  intro n hn hu
  by_cases h : n < M
  · exact left n hn h
  · exact right n (by omega) hu

theorem certified (w : Window) {policies : List Policy} {highMasks : List Mask}
    (early : ∀ s ∈ policies, PolicySound s)
    (high : safeRows highMasks)
    (atlas : ∀ r ∈ w.atlas, LocalSafe w.inner w.outer r)
    (cons : consistent w policies highMasks = true)
    (ar : HeptagonalWheel.arithmeticOK w.lower w.upper 3003 w.height w.early w.others = true)
    (check : HeptagonalWheel.check w.lower w.upper 3003 w.height w.early w.others w.repair = true)
    (fix : ∀ n ∈ w.repair, TwoPractical n) : Interval w.lower w.upper := by
  intro n hn hu
  by_contra fail
  have miss (r : HeptagonalWheel.Row) (mem : r ∈ w.early ++ w.others) :
      r.mask.testBit (n % r.prime) = false := by
    apply Bool.eq_false_iff.2
    exact fun h => fail (row_hit_two cons early atlas high hn hu mem h)
  apply fail
  apply fix
  exact HeptagonalWheel.check_sound ar check hn hu
    (fun r h => miss r (List.mem_append_left _ h))
    (fun r h => miss r (List.mem_append_right _ h))

end HeptagonalAnnulus.CompactRange

namespace HeptagonalAnnulus.PrimeFormal.AtlasPacked

structure RawBank where
  a : Nat
  b : Nat
  fuel : Nat
  inv : Nat
  phases : Nat
deriving DecidableEq, Repr

structure Entry where
  p : Nat
  mask : Nat
  roots : Nat
  single : Bool
  banks : List RawBank
deriving DecidableEq, Repr

def phaseLabel (width data r : Nat) := (data >>> (width*(r-1))) % (2^width)

/-- Recover the marked input classes and also a valid candidate root for each class. -/
def rootTable (p : Nat) (take : Nat → Bool) : Nat × Nat :=
  let inv := ((List.range p).find? (fun i => 40*i%p == 1)).getD 0
  (List.range (p/2+1)).foldl (fun s r =>
    if take r then
      let t := (r*r + 9*(p-1))*inv % p
      (s.1 ||| (1 <<< t), s.2 ||| (r <<< (8*t)))
    else s) (0,0)

def phaseMask (p width phases label : Nat) : Nat :=
  (List.range (p/2)).foldl (fun mask i =>
    let r := i+1
    if phaseLabel width phases r == label then
      mask ||| (1 <<< r) ||| (1 <<< (p-r)) else mask) 0

def readEntry (source : Nat) : Entry × Nat :=
  let p := source%128
  let count := (source >>> 7)%8
  let z := source >>> 10
  if count=0 then
    let phases := z >>> 15
    let table := rootTable p phases.testBit
    let bank : RawBank := ⟨z%16,(z >>> 4)%8,(z >>> 7)%256+1,0,0⟩
    (⟨p,table.1,table.2,true,[bank]⟩,phases >>> (p/2+1))
  else
    let phases := z >>> (22*count)
    let width := count.log2+1
    let table := rootTable p (fun r => r != 0 && phaseLabel width phases r != 0)
    let banks := (List.range count).map fun i =>
      let spec := z >>> (22*i)
      (⟨spec%16,(spec >>> 4)%8,(spec >>> 7)%256+1,(spec >>> 15)%128,
        phaseMask p width phases (i+1)⟩ : RawBank)
    (⟨p,table.1,table.2,false,banks⟩,phases >>> (width*(p/2)))

def decodeEntries : Nat → Nat → List Entry
  | 0, _ => []
  | n+1, z => let (r,next) := readEntry z; r :: decodeEntries n next

def entries (data : Nat) : List Entry := decodeEntries (data%32) (data >>> 5)

def projected (data : Nat) : List (Nat × Nat) := (entries data).map (fun r => (r.p,r.mask))

theorem empty_entries : entries 0 = [] := rfl

end HeptagonalAnnulus.PrimeFormal.AtlasPacked

namespace HeptagonalAnnulus.PrimeFormal.AtlasPacked

/-- The packed lookup chooses the least root. Only its half of the full phase mask is needed. -/
def RawBank.toBank (p : ℕ) (b : RawBank) : PhaseBank :=
  ⟨2,0,b.a,b.b,b.fuel,b.inv,b.phases % 2^(p/2+1)⟩

def entryCheck (lo hi : ℕ) (row : Entry) : Bool :=
  (decide row.p.Prime && decide (Nat.Coprime 10 row.p)) &&
    if row.single then
      match row.banks with
      | [b] => localOneCheck b.fuel lo hi row.p 2 0 b.a b.b row.mask row.roots
      | _ => false
    else localPairedCheck lo hi row.p row.mask row.roots (row.banks.map (RawBank.toBank row.p))

theorem entry_sound {lo hi : ℕ} (hlo : 0 < lo) (row : Entry)
    (h : entryCheck lo hi row = true) : LocalSafe lo hi (row.p,row.mask) := by
  unfold entryCheck at h
  obtain ⟨arith,checked⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hc⟩ := Bool.and_eq_true_iff.mp arith
  have hprime : row.p.Prime := of_decide_eq_true hp
  have hcop : IsCoprime (10:ℤ) (row.p:ℤ) := Nat.Coprime.isCoprime (of_decide_eq_true hc)
  split at checked
  · split at checked
    · exact localOneCheck_sound hlo hprime hcop checked
    · contradiction
  · exact localPairedCheck_sound hlo hprime hcop checked

def packedCheck (lo hi data : ℕ) : Bool := (entries data).all (entryCheck lo hi)

theorem packedCheck_sound {lo hi data : ℕ} (hlo : 0 < lo) (h : packedCheck lo hi data = true) :
    ∀ r ∈ projected data, LocalSafe lo hi r := by
  intro r hr
  obtain ⟨row,hm,rfl⟩ := List.mem_map.mp hr
  exact entry_sound hlo row (List.all_eq_true.mp h row hm)

end HeptagonalAnnulus.PrimeFormal.AtlasPacked

namespace HeptagonalWheel.Packed

/-- The inverse is zero exactly for the four primes making up the wheel. -/
def decodeRows : List (Nat × Nat) → Nat → List Row × List Row
  | [], _ => ([],[])
  | (p,inv)::rest, data =>
    let mask := data % (1 <<< p)
    let (early,other) := decodeRows rest (data >>> p)
    if mask=0 then (early,other)
    else if inv=0 then (⟨p,mask,inv⟩::early,other)
    else (early,⟨p,mask,inv⟩::other)

/-- Offsets from the left endpoint suffice to restore the exact ordinary inputs. -/
def readValues (base width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, data => (base+data%(1 <<< width)) :: readValues base width n (data >>> width)

end HeptagonalWheel.Packed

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

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_00 : PrimeRange 13 4096 4224 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=42) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_01 : PrimeRange 13 4224 4352 :=
  PrimeRange.of_band (A:=10) (F:=1) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=8) (b:=1) (fuel:=26) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_02 : PrimeRange 13 4352 4608 :=
  PrimeRange.of_band (A:=10) (F:=1) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=8) (b:=1) (fuel:=26) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_03 : PrimeRange 13 4608 4864 :=
  PrimeRange.of_band (A:=10) (F:=1) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=8) (b:=1) (fuel:=24) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_04 : PrimeRange 13 4864 5120 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=54) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_05 : PrimeRange 13 5120 5248 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=50) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_06 : PrimeRange 13 5248 5376 :=
  PrimeRange.of_band (A:=8) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=6) (b:=2) (fuel:=26) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_07 : PrimeRange 13 5376 5632 :=
  PrimeRange.of_band (A:=8) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=6) (b:=2) (fuel:=26) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_08 : PrimeRange 13 5632 6144 :=
  PrimeRange.of_band (A:=8) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=6) (b:=2) (fuel:=24) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_09 : PrimeRange 13 6144 6400 :=
  PrimeRange.of_band (A:=8) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=6) (b:=2) (fuel:=32) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_10 : PrimeRange 13 6400 6528 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_11 : PrimeRange 13 6528 6656 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=26) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_12 : PrimeRange 13 6656 7168 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=26) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_13 : PrimeRange 13 7168 7424 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=24) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_14 : PrimeRange 13 7424 7680 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=24) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_15 : PrimeRange 13 7680 7808 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=24) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_16 : PrimeRange 13 7808 7872 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=22) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_17 : PrimeRange 13 7872 7936 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=22) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_18 : PrimeRange 13 7936 8000 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=28) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_19 : PrimeRange 13 8000 8032 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=42) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_20 : PrimeRange 13 8032 8064 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=38) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle13_21 : PrimeRange 13 8064 8192 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=13) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=38) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle13 : PrimeRange 13 4096 8192 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle13_00 rowSingle13_01) (PrimeRange.join rowSingle13_02 (PrimeRange.join rowSingle13_03 rowSingle13_04))) (PrimeRange.join (PrimeRange.join rowSingle13_05 (PrimeRange.join rowSingle13_06 rowSingle13_07)) (PrimeRange.join rowSingle13_08 (PrimeRange.join rowSingle13_09 rowSingle13_10)))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle13_11 rowSingle13_12) (PrimeRange.join rowSingle13_13 (PrimeRange.join rowSingle13_14 rowSingle13_15))) (PrimeRange.join (PrimeRange.join rowSingle13_16 (PrimeRange.join rowSingle13_17 rowSingle13_18)) (PrimeRange.join rowSingle13_19 (PrimeRange.join rowSingle13_20 rowSingle13_21)))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle13 {n : ℕ} {w : ℤ} (sq : (13:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 41943040 ≤ n) : TwoPractical n :=
  prime_octave (B:=4096) (by decide) rangesSingle13 ⟨4,(-3),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_00 : PrimeRange 3 256 288 :=
  PrimeRange.of_band (A:=4) (F:=2) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=2) (b:=2) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_01 : PrimeRange 3 288 304 :=
  PrimeRange.of_band (A:=4) (F:=2) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=2) (b:=2) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_02 : PrimeRange 3 304 320 :=
  PrimeRange.of_band (A:=2) (F:=2) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=0) (b:=2) (fuel:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_03 : PrimeRange 3 320 352 :=
  PrimeRange.of_band (A:=7) (F:=2) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=5) (b:=2) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_04 : PrimeRange 3 352 368 :=
  PrimeRange.of_band (A:=7) (F:=1) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=5) (b:=1) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_05 : PrimeRange 3 368 384 :=
  PrimeRange.of_band (A:=7) (F:=1) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=5) (b:=1) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_06 : PrimeRange 3 384 400 :=
  PrimeRange.of_band (A:=7) (F:=1) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=5) (b:=1) (fuel:=12) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_07 : PrimeRange 3 400 416 :=
  PrimeRange.of_band (A:=9) (F:=0) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=7) (b:=0) (fuel:=8) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_08 : PrimeRange 3 416 448 :=
  PrimeRange.of_band (A:=7) (F:=1) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=5) (b:=1) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_09 : PrimeRange 3 448 480 :=
  PrimeRange.of_band (A:=5) (F:=2) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=3) (b:=2) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_10 : PrimeRange 3 480 496 :=
  PrimeRange.of_band (A:=5) (F:=2) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=3) (b:=2) (fuel:=10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle3_11 : PrimeRange 3 496 512 :=
  PrimeRange.of_band (A:=5) (F:=1) (by decide)
    (bankCheck_sound (p:=3) (u:=2) (v:=0) (a:=3) (b:=1) (fuel:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle3 : PrimeRange 3 256 512 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle3_00 (PrimeRange.join rowSingle3_01 rowSingle3_02)) (PrimeRange.join rowSingle3_03 (PrimeRange.join rowSingle3_04 rowSingle3_05))) (PrimeRange.join (PrimeRange.join rowSingle3_06 (PrimeRange.join rowSingle3_07 rowSingle3_08)) (PrimeRange.join rowSingle3_09 (PrimeRange.join rowSingle3_10 rowSingle3_11))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle3 {n : ℕ} {w : ℤ} (sq : (3:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 163840 ≤ n) : TwoPractical n :=
  prime_octave (B:=256) (by decide) rangesSingle3 ⟨1,(-3),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle7_00 : PrimeRange 7 2048 2304 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=7) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=38) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle7_01 : PrimeRange 7 2304 2560 :=
  PrimeRange.of_band (A:=7) (F:=2) (by decide)
    (bankCheck_sound (p:=7) (u:=2) (v:=0) (a:=5) (b:=2) (fuel:=16) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle7_02 : PrimeRange 7 2560 2816 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=7) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle7_03 : PrimeRange 7 2816 3072 :=
  PrimeRange.of_band (A:=7) (F:=2) (by decide)
    (bankCheck_sound (p:=7) (u:=2) (v:=0) (a:=5) (b:=2) (fuel:=14) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle7_04 : PrimeRange 7 3072 3584 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=7) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=54) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle7_05 : PrimeRange 7 3584 4096 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=7) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle7 : PrimeRange 7 2048 4096 :=
  (PrimeRange.join (PrimeRange.join rowSingle7_00 (PrimeRange.join rowSingle7_01 rowSingle7_02)) (PrimeRange.join rowSingle7_03 (PrimeRange.join rowSingle7_04 rowSingle7_05)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle7 {n : ℕ} {w : ℤ} (sq : (7:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 10485760 ≤ n) : TwoPractical n :=
  prime_octave (B:=2048) (by decide) rangesSingle7 ⟨5,(-7),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_00 : List PhaseBank := [⟨2,0,3,0,3,1,240⟩,⟨2,0,1,1,3,3,516⟩,⟨2,0,4,1,29,10,264⟩,⟨2,0,3,2,53,4,1026⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_00 : PairedRange 11 256 320 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_01 : List PhaseBank := [⟨2,0,1,1,3,3,612⟩,⟨2,0,3,0,9,1,264⟩,⟨2,0,4,1,29,10,144⟩,⟨2,0,3,2,53,4,1026⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_01 : PairedRange 11 320 336 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_02 : List PhaseBank := [⟨2,0,1,1,3,3,1638⟩,⟨2,0,4,1,23,10,408⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_02 : PairedRange 11 336 352 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_03 : List PhaseBank := [⟨2,0,1,1,3,3,1638⟩,⟨2,0,4,1,31,10,408⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_03 : PairedRange 11 352 384 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_04 : List PhaseBank := [⟨2,0,1,1,3,3,1902⟩,⟨2,0,4,1,21,10,144⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_04 : PairedRange 11 384 416 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_05 : List PhaseBank := [⟨2,0,1,1,3,3,2046⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_05 : PairedRange 11 416 432 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_06 : List PhaseBank := [⟨2,0,1,1,9,3,2046⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_06 : PairedRange 11 432 440 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_07 : List PhaseBank := [⟨2,0,2,1,13,7,1782⟩,⟨2,0,5,1,33,5,264⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_07 : PairedRange 11 440 448 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired11_08 : List PhaseBank := [⟨2,0,2,1,5,7,1170⟩,⟨2,0,5,1,27,5,360⟩,⟨2,0,3,2,45,4,516⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired11_08 : PairedRange 11 448 512 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired11_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired11 : PairedRange 11 256 512 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired11_00 rowPaired11_01) (PairedRange.join rowPaired11_02 rowPaired11_03)) (PairedRange.join (PairedRange.join rowPaired11_04 rowPaired11_05) (PairedRange.join rowPaired11_06 (PairedRange.join rowPaired11_07 rowPaired11_08))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired11 {n : ℕ} {w : ℤ} (sq : (11:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(11:ℤ) ∣ w) (hn : 163840 ≤ n) : TwoPractical n :=
  paired_octave (B:=256) (by decide) rangesPaired11 ⟨10,(-9),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_00 : List PhaseBank := [⟨2,0,0,2,3,12,2040⟩,⟨2,0,6,1,31,5,6150⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_00 : PairedRange 13 1024 1152 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_01 : List PhaseBank := [⟨2,0,5,0,3,11,1560⟩,⟨2,0,3,1,5,1,480⟩,⟨2,0,6,1,39,5,6150⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_01 : PairedRange 13 1152 1280 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_02 : List PhaseBank := [⟨2,0,5,0,3,11,3612⟩,⟨2,0,3,1,13,1,480⟩,⟨2,0,1,2,11,6,4098⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_02 : PairedRange 13 1280 1312 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_03 : List PhaseBank := [⟨2,0,5,0,3,11,3900⟩,⟨2,0,1,2,9,6,4290⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_03 : PairedRange 13 1312 1344 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_04 : List PhaseBank := [⟨2,0,5,0,3,11,3900⟩,⟨2,0,3,1,7,1,192⟩,⟨2,0,1,2,9,6,4098⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_04 : PairedRange 13 1344 1408 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_05 : List PhaseBank := [⟨2,0,5,0,3,11,3900⟩,⟨2,0,3,1,3,1,192⟩,⟨2,0,1,2,5,6,4098⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_05 : PairedRange 13 1408 1536 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_06 : List PhaseBank := [⟨2,0,3,1,7,1,1008⟩,⟨2,0,1,2,9,6,5130⟩,⟨2,0,5,0,9,11,2052⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_06 : PairedRange 13 1536 1600 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_07 : List PhaseBank := [⟨2,0,4,2,29,4,8190⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_07 : PairedRange 13 1600 1604 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_08 : List PhaseBank := [⟨2,0,4,2,25,4,8190⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_08 : PairedRange 13 1604 1608 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_09 : List PhaseBank := [⟨2,0,4,2,25,4,8190⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_09 : PairedRange 13 1608 1616 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_10 : List PhaseBank := [⟨2,0,3,1,11,1,2040⟩,⟨2,0,4,2,33,4,6150⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_10 : PairedRange 13 1616 1632 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_11 : List PhaseBank := [⟨2,0,3,1,7,1,2040⟩,⟨2,0,1,2,7,6,4098⟩,⟨2,0,4,2,25,4,2052⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_11 : PairedRange 13 1632 1664 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_11) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_12 : List PhaseBank := [⟨2,0,3,1,3,1,2040⟩,⟨2,0,1,2,7,6,4098⟩,⟨2,0,4,2,23,4,2052⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_12 : PairedRange 13 1664 1728 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_12) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_13 : List PhaseBank := [⟨2,0,3,1,3,1,2040⟩,⟨2,0,1,2,7,6,4098⟩,⟨2,0,3,3,45,12,2052⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_13 : PairedRange 13 1728 1792 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_13) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired13_14 : List PhaseBank := [⟨2,0,3,1,3,1,4092⟩,⟨2,0,1,2,3,6,4098⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired13_14 : PairedRange 13 1792 2048 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired13_14) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired13 : PairedRange 13 1024 2048 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired13_00 (PairedRange.join rowPaired13_01 rowPaired13_02)) (PairedRange.join (PairedRange.join rowPaired13_03 rowPaired13_04) (PairedRange.join rowPaired13_05 rowPaired13_06))) (PairedRange.join (PairedRange.join (PairedRange.join rowPaired13_07 rowPaired13_08) (PairedRange.join rowPaired13_09 rowPaired13_10)) (PairedRange.join (PairedRange.join rowPaired13_11 rowPaired13_12) (PairedRange.join rowPaired13_13 rowPaired13_14))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired13 {n : ℕ} {w : ℤ} (sq : (13:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(13:ℤ) ∣ w) (hn : 2621440 ≤ n) : TwoPractical n :=
  paired_octave (B:=1024) (by decide) rangesPaired13 ⟨4,(-3),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_00 : List PhaseBank := [⟨2,0,2,1,3,1,8160⟩,⟨2,0,2,2,11,7,73746⟩,⟨2,0,6,2,161,10,49164⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_00 : PairedRange 17 1024 1280 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_01 : List PhaseBank := [⟨2,0,2,1,3,1,65532⟩,⟨2,0,0,2,3,11,65538⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_01 : PairedRange 17 1280 1344 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_02 : List PhaseBank := [⟨2,0,0,2,3,11,111798⟩,⟨2,0,3,1,15,9,17160⟩,⟨2,0,5,0,7,7,2112⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_02 : PairedRange 17 1344 1408 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_03 : List PhaseBank := [⟨2,0,0,2,3,11,112566⟩,⟨2,0,5,0,3,7,2112⟩,⟨2,0,3,1,9,9,16392⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_03 : PairedRange 17 1408 1536 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_04 : List PhaseBank := [⟨2,0,5,0,3,7,75858⟩,⟨2,0,1,2,7,14,37668⟩,⟨2,0,3,1,9,9,16392⟩,⟨2,0,4,2,59,6,1152⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_04 : PairedRange 17 1536 1664 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_05 : List PhaseBank := [⟨2,0,5,0,3,7,76626⟩,⟨2,0,5,1,11,15,20520⟩,⟨2,0,5,2,51,3,33924⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_05 : PairedRange 17 1664 1792 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_06 : List PhaseBank := [⟨2,0,5,0,3,7,93018⟩,⟨2,0,3,2,23,12,38052⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_06 : PairedRange 17 1792 1920 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired17_07 : List PhaseBank := [⟨2,0,3,1,3,9,86058⟩,⟨2,0,5,0,9,7,33540⟩,⟨2,0,5,2,57,3,11472⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired17_07 : PairedRange 17 1920 2048 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired17_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired17 : PairedRange 17 1024 2048 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired17_00 rowPaired17_01) (PairedRange.join rowPaired17_02 rowPaired17_03)) (PairedRange.join (PairedRange.join rowPaired17_04 rowPaired17_05) (PairedRange.join rowPaired17_06 rowPaired17_07)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired17 {n : ℕ} {w : ℤ} (sq : (17:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(17:ℤ) ∣ w) (hn : 2621440 ≤ n) : TwoPractical n :=
  paired_octave (B:=1024) (by decide) rangesPaired17 ⟨12,(-7),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired19_00 : List PhaseBank := [⟨2,0,2,1,3,10,344106⟩,⟨2,0,0,2,3,8,8256⟩,⟨2,0,6,1,53,3,8064⟩,⟨2,0,6,2,177,12,163860⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired19_00 : PairedRange 19 1024 1280 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired19_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired19_01 : List PhaseBank := [⟨2,0,2,2,13,2,311250⟩,⟨2,0,5,2,71,5,213036⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired19_01 : PairedRange 19 1280 1536 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired19_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired19_02 : List PhaseBank := [⟨2,0,0,2,3,8,372570⟩,⟨2,0,3,1,5,5,131076⟩,⟨2,0,3,2,19,1,16416⟩,⟨2,0,5,2,59,5,4224⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired19_02 : PairedRange 19 1536 1792 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired19_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired19_03 : List PhaseBank := [⟨2,0,5,0,3,11,305490⟩,⟨2,0,3,1,3,5,131076⟩,⟨2,0,5,2,55,5,87720⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired19_03 : PairedRange 19 1792 2048 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired19_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired19 : PairedRange 19 1024 2048 :=
  (PairedRange.join (PairedRange.join rowPaired19_00 rowPaired19_01) (PairedRange.join rowPaired19_02 rowPaired19_03))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired19 {n : ℕ} {w : ℤ} (sq : (19:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(19:ℤ) ∣ w) (hn : 2621440 ≤ n) : TwoPractical n :=
  paired_octave (B:=1024) (by decide) rangesPaired19 ⟨2,(-1),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_00 : List PhaseBank := [⟨2,0,3,1,3,18,1526050650⟩,⟨2,0,3,2,11,16,83886240⟩,⟨2,0,6,0,5,19,147456⟩,⟨2,0,6,2,73,2,537399300⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_00 : PairedRange 31 4096 4608 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_01 : List PhaseBank := [⟨2,0,3,1,3,18,2130177918⟩,⟨2,0,1,2,3,2,16777344⟩,⟨2,0,6,2,67,2,528384⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_01 : PairedRange 31 4608 4864 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_02 : List PhaseBank := [⟨2,0,1,2,7,2,267919344⟩,⟨2,0,4,1,11,9,805675020⟩,⟨2,0,6,0,7,19,147456⟩,⟨2,0,6,1,35,10,1073741826⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_02 : PairedRange 31 4864 4992 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_03 : List PhaseBank := [⟨2,0,1,2,3,2,267919344⟩,⟨2,0,4,1,12,9,1610981382⟩,⟨2,0,6,0,7,19,147456⟩,⟨2,0,2,2,7,1,268435464⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_03 : PairedRange 31 4992 5120 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_04 : List PhaseBank := [⟨2,0,1,2,3,2,536354808⟩,⟨2,0,6,0,3,19,1073889282⟩,⟨2,0,4,1,9,9,536969220⟩,⟨2,0,6,2,59,2,270336⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_04 : PairedRange 31 5120 5632 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_05 : List PhaseBank := [⟨2,0,1,2,3,2,1073643516⟩,⟨2,0,4,2,19,8,1073840130⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_05 : PairedRange 31 5632 5888 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_06 : List PhaseBank := [⟨2,0,1,2,3,2,2147385342⟩,⟨2,0,4,1,13,9,98304⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_06 : PairedRange 31 5888 6016 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_07 : List PhaseBank := [⟨2,0,1,2,9,2,1061158140⟩,⟨2,0,6,0,5,19,1077936642⟩,⟨2,0,6,1,19,10,8388864⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_07 : PairedRange 31 6016 6144 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_08 : List PhaseBank := [⟨2,0,6,0,3,19,1264212690⟩,⟨2,0,4,1,3,9,603979812⟩,⟨2,0,2,2,11,1,368640⟩,⟨2,0,6,1,11,10,8388864⟩,⟨2,0,4,3,77,14,270533640⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_08 : PairedRange 31 6144 6656 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_09 : List PhaseBank := [⟨2,0,6,0,3,19,1801181910⟩,⟨2,0,4,2,23,8,77866272⟩,⟨2,0,4,3,57,14,268435464⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_09 : PairedRange 31 6656 7168 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_10 : List PhaseBank := [⟨2,0,4,1,3,9,1690932006⟩,⟨2,0,2,2,9,1,417792⟩,⟨2,0,7,1,27,5,303040584⟩,⟨2,0,4,3,53,14,153093264⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_10 : PairedRange 31 7168 7680 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_11 : List PhaseBank := [⟨2,0,4,1,3,9,1724486502⟩,⟨2,0,4,2,15,8,2515968⟩,⟨2,0,4,3,45,14,419430552⟩,⟨2,0,6,1,17,10,1050624⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_11 : PairedRange 31 7680 7936 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_11) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_12 : List PhaseBank := [⟨2,0,4,1,7,9,1724756838⟩,⟨2,0,7,2,81,1,288509064⟩,⟨2,0,5,3,113,7,134217744⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_12 : PairedRange 31 7936 8064 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_12) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired31_13 : List PhaseBank := [⟨2,0,4,1,3,9,1725807462⟩,⟨2,0,7,0,10,25,285360264⟩,⟨2,0,4,2,23,8,2098176⟩,⟨2,0,6,2,55,2,134217744⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired31_13 : PairedRange 31 8064 8192 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired31_13) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired31 : PairedRange 31 4096 8192 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired31_00 (PairedRange.join rowPaired31_01 rowPaired31_02)) (PairedRange.join (PairedRange.join rowPaired31_03 rowPaired31_04) (PairedRange.join rowPaired31_05 rowPaired31_06))) (PairedRange.join (PairedRange.join rowPaired31_07 (PairedRange.join rowPaired31_08 rowPaired31_09)) (PairedRange.join (PairedRange.join rowPaired31_10 rowPaired31_11) (PairedRange.join rowPaired31_12 rowPaired31_13))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired31 {n : ℕ} {w : ℤ} (sq : (31:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(31:ℤ) ∣ w) (hn : 41943040 ≤ n) : TwoPractical n :=
  paired_octave (B:=4096) (by decide) rangesPaired31 ⟨28,(-9),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_00 : List PhaseBank := [⟨2,0,5,0,7,30,6930238315302⟩,⟨2,0,1,2,9,2,1178431677576⟩,⟨2,0,5,1,23,6,549840355344⟩,⟨2,0,5,2,73,27,143720448⟩,⟨2,0,4,3,177,28,137438953536⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_00 : PairedRange 43 4096 4224 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_01 : List PhaseBank := [⟨2,0,5,0,3,30,6930255616806⟩,⟨2,0,5,1,15,6,1657924617240⟩,⟨2,0,1,2,11,2,1610637312⟩,⟨2,0,5,2,61,27,68863197312⟩,⟨2,0,4,3,171,28,137438953536⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_01 : PairedRange 43 4224 4352 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_02 : List PhaseBank := [⟨2,0,5,0,3,30,6930792504102⟩,⟨2,0,3,2,19,22,1865291080920⟩,⟨2,0,6,2,91,35,9437184⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_02 : PairedRange 43 4352 4608 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_03 : List PhaseBank := [⟨2,0,5,0,3,30,7617987271542⟩,⟨2,0,1,2,17,2,78383162496⟩,⟨2,0,5,1,19,6,1099578867720⟩,⟨2,0,6,2,93,35,9437184⟩,⟨2,0,1,4,97,19,134283264⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_03 : PairedRange 43 4608 4672 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_04 : List PhaseBank := [⟨2,0,5,0,3,30,7618121554806⟩,⟨2,0,3,1,11,24,1108168803336⟩,⟨2,0,1,2,17,2,69793226880⟩,⟨2,0,6,2,93,35,9437184⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_04 : PairedRange 43 4672 4736 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_05 : List PhaseBank := [⟨2,0,5,0,3,30,7618121554806⟩,⟨2,0,1,2,9,2,78383162496⟩,⟨2,0,3,1,11,24,1099578867720⟩,⟨2,0,6,2,89,35,9437184⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_05 : PairedRange 43 4736 4864 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_06 : List PhaseBank := [⟨2,0,3,1,7,24,5680447264074⟩,⟨2,0,6,0,11,15,571901823504⟩,⟨2,0,3,2,21,22,344671133856⟩,⟨2,0,6,2,91,35,2199072800772⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_06 : PairedRange 43 4864 5120 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_07 : List PhaseBank := [⟨2,0,3,1,11,24,5680453555530⟩,⟨2,0,1,2,11,2,22548589056⟩,⟨2,0,6,0,11,15,618609574032⟩,⟨2,0,6,2,89,35,2474481303588⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_07 : PairedRange 43 5120 5248 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_08 : List PhaseBank := [⟨2,0,3,1,7,24,5681527305546⟩,⟨2,0,6,0,11,15,618609574032⟩,⟨2,0,1,2,6,2,21474839040⟩,⟨2,0,6,2,79,35,2474481303588⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_08 : PairedRange 43 5248 5376 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_09 : List PhaseBank := [⟨2,0,3,1,3,24,6231283119450⟩,⟨2,0,3,2,11,22,365072222880⟩,⟨2,0,6,2,79,35,2199737679876⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_09 : PairedRange 43 5376 5632 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_10 : List PhaseBank := [⟨2,0,3,1,3,24,6506697913722⟩,⟨2,0,1,2,3,2,21474839040⟩,⟨2,0,6,0,9,15,68853760128⟩,⟨2,0,6,2,67,35,2199066509316⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_10 : PairedRange 43 5632 6144 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_11 : List PhaseBank := [⟨2,0,3,1,3,24,8710025575806⟩,⟨2,0,1,2,3,2,85899346560⟩,⟨2,0,6,0,5,15,134283264⟩,⟨2,0,6,2,79,35,33816576⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_11 : PairedRange 43 6144 6656 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_11) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_12 : List PhaseBank := [⟨2,0,1,2,3,2,549621727200⟩,⟨2,0,4,1,11,12,3848306425884⟩,⟨2,0,6,2,79,35,4398164869122⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_12 : PairedRange 43 6656 6912 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_12) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_13 : List PhaseBank := [⟨2,0,1,2,3,2,549688967136⟩,⟨2,0,3,2,13,22,6047365070874⟩,⟨2,0,5,1,21,6,2199038984196⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_13 : PairedRange 43 6912 7168 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_13) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired43_14 : List PhaseBank := [⟨2,0,1,2,3,2,1099444781040⟩,⟨2,0,6,1,17,3,6597096505350⟩,⟨2,0,6,2,65,35,40108032⟩,⟨2,0,4,3,87,28,1099511627784⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired43_14 : PairedRange 43 7168 8192 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired43_14) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired43 : PairedRange 43 4096 8192 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired43_00 (PairedRange.join rowPaired43_01 rowPaired43_02)) (PairedRange.join (PairedRange.join rowPaired43_03 rowPaired43_04) (PairedRange.join rowPaired43_05 rowPaired43_06))) (PairedRange.join (PairedRange.join (PairedRange.join rowPaired43_07 rowPaired43_08) (PairedRange.join rowPaired43_09 rowPaired43_10)) (PairedRange.join (PairedRange.join rowPaired43_11 rowPaired43_12) (PairedRange.join rowPaired43_13 rowPaired43_14))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired43 {n : ℕ} {w : ℤ} (sq : (43:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(43:ℤ) ∣ w) (hn : 41943040 ≤ n) : TwoPractical n :=
  paired_octave (B:=4096) (by decide) rangesPaired43 ⟨13,(-3),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_00 : List PhaseBank := [⟨2,0,3,1,17,2,126⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_00 : PairedRange 7 128 144 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_01 : List PhaseBank := [⟨2,0,3,1,21,2,126⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_01 : PairedRange 7 144 160 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_02 : List PhaseBank := [⟨2,0,3,1,19,2,126⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_02 : PairedRange 7 160 176 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_03 : List PhaseBank := [⟨2,0,3,0,3,3,90⟩,⟨2,0,3,1,13,2,36⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_03 : PairedRange 7 176 192 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_04 : List PhaseBank := [⟨2,0,4,1,21,1,126⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_04 : PairedRange 7 192 224 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_05 : List PhaseBank := [⟨2,0,1,1,3,1,60⟩,⟨2,0,4,1,19,1,66⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_05 : PairedRange 7 224 240 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_06 : List PhaseBank := [⟨2,0,1,1,3,1,60⟩,⟨2,0,4,0,9,5,66⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_06 : PairedRange 7 240 248 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired7_07 : List PhaseBank := [⟨2,0,1,1,3,1,126⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired7_07 : PairedRange 7 248 256 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired7_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired7 : PairedRange 7 128 256 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired7_00 rowPaired7_01) (PairedRange.join rowPaired7_02 rowPaired7_03)) (PairedRange.join (PairedRange.join rowPaired7_04 rowPaired7_05) (PairedRange.join rowPaired7_06 rowPaired7_07)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired7 {n : ℕ} {w : ℤ} (sq : (7:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(7:ℤ) ∣ w) (hn : 40960 ≤ n) : TwoPractical n :=
  paired_octave (B:=128) (by decide) rangesPaired7 ⟨5,(-7),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.CompactRange.Piece2
open LowJoin PrimeFormal HeptagonalWheel.Packed


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good01 : PolicySound (41943040,13,0x1bb) :=
  policy_of_table (paired:=false) (roots:=[3,6,0,5,0,1,0,4,2,0,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle13 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good06 : PolicySound (163840,3,0x3) :=
  policy_of_table (paired:=false) (roots:=[0,1,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle3 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good08 : PolicySound (10485760,7,0x53) :=
  policy_of_table (paired:=false) (roots:=[3,0,0,0,1,0,2]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle7 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good09 : PolicySound (163840,11,0x97) :=
  policy_of_table (paired:=true) (roots:=[3,4,1,0,2,0,0,5,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired11 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good10 : PolicySound (2621440,13,0x1ab) :=
  policy_of_table (paired:=true) (roots:=[3,6,0,5,0,1,0,4,2,0,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired13 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good11 : PolicySound (2621440,17,0x7417) :=
  policy_of_table (paired:=true) (roots:=[3,7,2,0,4,0,0,0,0,0,1,0,8,6,5,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired17 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good12 : PolicySound (2621440,19,0x6a193) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,0,6,0,0,2,5,0,0,0,0,4,0,1,0,9,8]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired19 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good16 : PolicySound (41943040,31,0x90ea3db) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,6,13,0,1,14,9,11,0,0,0,8,0,12,0,10,4,5,0,0,0,0,15,0,0,2,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired31 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good18 : PolicySound (41943040,43,0x2c41d1f7293) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,0,13,0,0,17,0,5,0,0,4,20,15,0,2,1,16,9,11,0,0,0,18,0,19,10,21,0,0,0,0,0,6,0,0,0,14,8,0,12,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired43 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good22 : PolicySound (40960,7,0x51) :=
  policy_of_table (paired:=true) (roots:=[3,0,0,0,1,0,2]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired7 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def ruleset : List Policy := [(41943040,13,0x1bb),(163840,3,0x3),(10485760,7,0x53),(163840,11,0x97),(2621440,13,0x1ab),(2621440,17,0x7417),(2621440,19,0x6a193),(41943040,31,0x90ea3db),(41943040,43,0x2c41d1f7293),(40960,7,0x51)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem early : ∀ r ∈ ruleset, PolicySound r := (policy_cons good01 (policy_cons good06 (policy_cons good08 (policy_cons good09 (policy_cons good10 (policy_cons good11 (policy_cons good12 (policy_cons good16 (policy_cons good18 (policy_cons good22 policy_nil))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem high : safeRows [] := by intro r h; simp at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data00 : Nat := 0xaaa95280640ab739c6100640a9e7cf8281902967107945241e4ce0183140a459f556b0280c1e4cc029102060d9d5540a090191160a0d17555a0184840206451396150ca6901049144749450e95040e484818463443d180ea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom00 : ∀ r ∈ AtlasPacked.projected data00, LocalSafe 632 671 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data01 : Nat := 0x3555aa500c8156e739e200c8152213000a4a8454995072292f4fb241e4c9f5550020300a44081834758941420224c9019145d55581836500819144da07069394021e4870384647594218a4040e48481846344c5280ea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom01 : ∀ r ∈ AtlasPacked.projected data01, LocalSafe 671 712 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data02 : Nat := 0x166446555912c8e8ca01904adcf7bc401902a4019122004a839122060d255c82554c81ba3140a44e018367d55540a03059302060d1d61505088584240645178154018384141649136ad7183e8c084921c06119156504064848184434435180ea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom02 : ∀ r ∈ AtlasPacked.projected data02, LocalSafe 712 756 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data03 : Nat := 0x15600855560302a4ca02904af2e0a0089932a6466111a45087932a0a45255482554c90593140644e018367d55550a03059302060d1d69585488404240645174fb48529a4141a481828464daf5c619a30212487018464615c48484180680101926344b5280ea
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom03 : ∀ r ∈ AtlasPacked.projected data03, LocalSafe 756 803 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data04 : Nat := 0x4020034060caf084018060105039144060d2b70ad40094002264c203910a060da968a28c30c4d904724a3421e4ca829122060e25548155589059338060d1f4096a54020e0cc019147545655102e509019145dee5e148a9050492060611936a560c6a907018444655c40ca318068010192634495280eb
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom04 : ∀ r ∈ AtlasPacked.projected data04, LocalSafe 803 853 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data05 : Nat := 0x80402680c195e9090300c020a0722880c1a57ff0fc043c99538c888922284449950522440c1b4a34830929c0706280c8a3e80ac4a83c2c21803228e98eeb25175211090848248b2e5b8892851fa418365050492060612135a560c66907018444655c597b2180680101926344ad280eb
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom05 : ∀ r ∈ AtlasPacked.projected data05, LocalSafe 853 906 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data06 : Nat := 0xa6c0c196a140a04d01832bfb9dce603c9956a152a012a01014885030694a332222c8a10b26440c1a4a34830a2891b28280c8a3f9c71803224e8c4f0c516d2090f24441c232ea7ab0a3948281c9030308c9adaa862f48040c90e0308c8caa8c0340080c921a09da502c43cb00ed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom06 : ∀ r ∈ AtlasPacked.projected data06, LocalSafe 906 962 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data07 : Nat := 0xaa6c0c196a542a04d01832bd2160505814140a45101834ad4295401540201910a060d295664455d142164ca819122060da512514514705841406451f50552551e1210c019147653486202e4c48492220611975b55851aa4181e501818464d563878e951c121008192647f0406488d04d52816c
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom07 : ∀ r ∈ AtlasPacked.projected data07, LocalSafe 962 1022 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data08 : Nat := 0x40200d01832ec00015536060cb50444019100441019134060d2f485854140505019144060d2b5aa550055402164c281834a6444119804882832a06452516514594704041406451fcf7cc019127452686102a508818445f3c0c0c2126ab04382d081032488f8300d011ac
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom08 : ∀ r ∈ AtlasPacked.projected data08, LocalSafe 1022 1085 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data09 : Nat := 0x4000c072060cbd10080409a03065d8002aaa6c0c196a08889322208820322680c1a5e92b0ac2a0b180b26880c1a56ad4aa80aa8100c8850306948888322289b0708540c8a4aaaa2ca2891328280c8a3e22800ca3c1c20c0b248e8a6b0e08bcb090924440c232e0464b01ab
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom09 : ∀ r ∈ AtlasPacked.projected data09, LocalSafe 1085 1152 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data10 : Nat := 0xe000c072060cbd14081409a03065d8000088c888888b03226c0c1a6a8888b333308980b26680c1a5eb2b0ae2a0a980b26280c8a20306d584aa000ab4010d26100c8a522222c88b26c1c215032292a10b208a2474a050b248f9119c88924f48302c90f0308ce8a4b0a203ca1103088b80474b022045cb01a0a9a602c434b00ee
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom10 : ∀ r ∈ AtlasPacked.projected data10, LocalSafe 1152 1224 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data11 : Nat := 0x3c00781c81832f450a8542680c197603222232222222c0c89b03069aa2222acc8aa2080c89a0306978b9a02c292c60349910708280c8b561aaa102abc04349970708100c8b52b22ac8cb26c14215032292d68c9e5a21352050d243814233fc4333220c5ca0c09243c0c233a28aca890324440c222e00c4a604c43d200ec
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom11 : ∀ r ∈ AtlasPacked.projected data11, LocalSafe 1224 1300 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data12 : Nat := 0x3e007c0e40c197aa8542a534060cbb5191d1191d11920164c5819136060db580015555ea00c0693340a0c101916bc5c54d6149616b69088384140645abc555fb555e4aa690b8384080645a9511564555360a10a8191496f764f99107690284921c06119fa11199106265078184475126612816144819245c097a50344c5300ec
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom12 : ∀ r ∈ AtlasPacked.projected data12, LocalSafe 1300 1381 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data13 : Nat := 0x155508001554804819172060d3d9119046451110444819134060d3b555591191911920164cd81834d703d55555ef850ae9068384040645af94d5158525460994220a10501916af9555e155592a4a42e0a10201916a61015029583a5a43a1649259dd9fa6441ba41226507018467c4446444603921e06111d775984a15a41616884819265c08ca40344bd300ec
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom13 : ∀ r ∈ AtlasPacked.projected data13, LocalSafe 1381 1467 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data14 : Nat := 0x15420644c380555428095556860164dc81834f64465119146465922164cd01834eda97a50d01405080693500e10581916d4085555554081a0e10101914bc5454561595220a10501914af5555e555592a2a42e0a10201916a46b6b7bf1c3a4a43a1648d8184696776771d106a90284921c06119f5111991061e5078184475dd665285290585a212064997008da4044435200ed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom14 : ∀ r ∈ AtlasPacked.projected data14, LocalSafe 1467 1558 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data15 : Nat := 0x12000180191324400008101e0322638000005550819130e055554b015555b180593120645c81836f54465519146455d22164c4819134060dbb7350949585014201a4d40384160645b5825555555420682840406452f59111d9564460b94220a10502916ac044a898004105922e061129181ade527462e50e8492360611a551191464487941c06111f555199118064878184477ffd0d282e009ca504c4b5300ef
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom15 : ∀ r ∈ AtlasPacked.projected data15, LocalSafe 1558 1655 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data16 : Nat := 0x1080000000200644cf001249000600644c9102102042780c898e00005555420644c3855a05680560150120645c82834f5c0568142950354221a4c68384120645bb4150549585414500e10581914d4055555555581a0a10101914be10c4810e6018365028592220611ab02155555f22a2a50b8184041049a9d7da9a5260e8a9118994360611a551191564485941c06111f44150b2080418894360680b058518064a1dfff3f4a0b8026e94130098a50444b5300f1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom16 : ∀ r ∈ AtlasPacked.projected data16, LocalSafe 1655 1758 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data17 : Nat := 0x2108400000400c899e012492400c00c8992214284084f019131c000aaaaa840c8986802a04a852a00a8ec1c20903229ea80ad02a02a40a8341c20903229da8a92b4ac2a0aa805082c0c8a6a0aaa1810e040c1528340c2010724d7ac1aaa46abc3054a1103081420935622354ccfe2545ca0209245c0c2353afa6a4a0a1d3521d07246c0c234a60609092248122250201a00e16142819287f4759984b05851c168860192677ffd05282e009aa504c515380f0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom17 : ∀ r ∈ AtlasPacked.projected data17, LocalSafe 1758 1867 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data18 : Nat := 0x600000ae0644d901010202040b0322699084210840200644cf049249248600644c950a142942780c898e01555555420644c350154054a950154760e10481914f5425485501561541a0e10481914ed45515256551554028416064535a9a104040410083921a06112fa411a4419b460b940a1248881846ac4446999844a89942e06112914565e505461e50e8392360611a526244961924010b44506ca840340140c943ea32ceb2382d116080a300c933b6aaad0a3b4a40209950340cb8025e941304ed30172
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom18 : ∀ r ∈ AtlasPacked.projected data18, LocalSafe 1867 1983 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data19 : Nat := 0x3e00002b8191366040c0818102c0c89a642108423188019133e9249249258019132552852a549e0322639555555550819130d4055a5569540551d82841206453d505561541558550682841206453b0000445190449500611003924d5555560202081a0610082924be94a52440c21562222cccc22543ca17030894b24125131120928c2ca010340740c91b030912ad2ae0a81c2c2810b44140c933ea3accaa582429b0340300c933b0aaab100926540d022f0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom19 : ∀ r ∈ AtlasPacked.projected data19, LocalSafe 1983 2106 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data20 : Nat := 0x81830306060b03226990846318c6200644cfb4924925b600644c954ad4a95a780c898ff5555555420644c3cf9f3e7c481912f7be7df3e240c897610848080c090c801c92803089ab4d482820a08041490d030897b228ca20c92303ca11030895a888b33328950f285c0c2253280a02828040d01d032492ad2afaaa1c242840340140c933ea2aacaa6c0d00c03248ead7abe28cd2950540500c2b2e0464b81b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom20 : ∀ r ∈ AtlasPacked.projected data20, LocalSafe 2106 2237 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data21 : Nat := 0x3ff80005703226cc1c183830705819134d8c6318c6310032267db692496db0032264ab56ad6ad3c0644c7ffeaaaaaa1032261880820b2d20a282bb05088c1c927b592c4e34c2650bb4691b44193479101e5140184400a49b5690505041414081921a06112f74519445914605940a0648881846ad4c056a9540901a0040648b82846a65a161535d20d95381688e819269569551550806802819247e855550849fa53606811d5aa558518a52806151702325c0d04b530172
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom21 : ∀ r ∈ AtlasPacked.projected data21, LocalSafe 2237 2376 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data22 : Nat := 0x7fff0002b81913670e1e1c1c382c0c89a6e739cc63188019133edb6d2db6d801913275eb5ebd69e032263aaaaaaaaaa2232222740c2210322a19000442aaa04401230724ec0c227a88eb23c88e322c910d26340c2220524ddccccc44a00c216a828a4a2a2828c0b28340c225ea142b050ac110708140c925607fc0080c91532b8b0ad2a040d020080a740c934a4aa58ab07070a04451040340cfffff394a0ead4aa85825094030a8b8048cb822047cb81b2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom22 : ∀ r ∈ AtlasPacked.projected data22, LocalSafe 2376 2524 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data23 : Nat := 0x1ffffc002b81913670f1e1e3c3c2c0c89a6e739ce739c8019133d145145155554516514f018460064549d7bf7af7e780c898e928a8202120240011d0308c81c928622208cd332088a2ec0c22305249ed6ef7bbd307942ed25050505852510019250061135656505151454081921a06112fc1e1e05032455910aaaaac1190b44080c92532b2a8a9aa80242810340740c934b2aa5aab07030a48209840340cfd2aaaab10172a6c0d023aac2aa100326500c2a2f0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom23 : ∀ r ∈ AtlasPacked.projected data23, LocalSafe 2524 2681 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data24 : Nat := 0x1fffffc00ae0644d9c7c78f8f9f0b032269b9ce77bdef200644cf4504945041041049053c0610c0392525d000000001030863a4a6b0a6a4a6b0a2ab83ca1d0308c8149386445f0aaaaaf1184603ca230524ec0c237a90c0a5292c4a4b260f28340c22769282fa82c2b2a202ca200324a00c236aaaaaa0100419e0b0a740d0010324d7ad52aa00aa8042d105032495c1aaaaaab592034080202820324d4fbdde740c914b2aaf2ab9209261c0c2840340cfb4a6a5b90132a701d096030acebc920a5815084112a400c9b2e0465281b1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom24 : ∀ r ∈ AtlasPacked.projected data24, LocalSafe 2681 2848 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data25 : Nat := 0x7ffffff00ae0644d954155055585541554155130184160645535114451146511645115450184200a454f018e481086481084c10c2650c03923c0611c9695a54d735c5415051c87940206107829271eef76ed6eb83ca1860400aaaaaab10048c1493b03089ea4a8292a4b0292c982ca0d03089dcceeeeea00c216aaaaaab10441130b44040c925e5aaaaaaaa49d0d2920340080c9352492492480da5216434a843c9a0070a040d044af2d0b8a04354a081d087030acfb4a6a0a900f2a702d096030aceb2f26a28ad2910b46400c9b2e045d281b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom25 : ∀ r ∈ AtlasPacked.projected data25, LocalSafe 2848 3026 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data26 : Nat := 0xaaaaaaaaaaaaaaa8041503095c0c8ab2cdd99913335e0e48d30160016a014221002100403921406114f4924936db300a48c9ffff7398ce43ca18f0c8c22248c82220cb20524740c22864412aaaaaaab104602ca3b03089ebca8292a4a8a82a9c0d0220324340c2376ec22688226892502c28f0340800c936aaaaaaaa100406152a040c925ea82aaa4aaa1e090a140c92564aaa90aaac480d002072494aaaaaad561c0d4484209810340d290892d922128a0795041684903930e06161f696d515201e54e04a12c06159dfff454c0b8048d28231
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom26 : ∀ r ∈ AtlasPacked.projected data26, LocalSafe 3026 3215 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data27 : Nat := 0xaaaaaaa00042aaaaaa10540c2570522ac80888440330040c891002bc1c9260308a986aa012abf5aab402ab8083ca0a03082014939e236c8e236c92216c92183ca180524780c2392aaaaaaa81404010140f0524040c228e888a22248c82222cb20324740c22860fffff03b03085e8cc8b3224c88822880c90d05089d96512c82410483014422442d1140b0a3c0d02003251aaaaaaaaab9044c2d11d0340040c935e52aa142aad180b26100d0256a322c8c8b2801c292034094a4acad2a404d187030a8feb72f0b070f46581c2860326cefff9fa605c01374c09804d530231
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom27 : ∀ r ∈ AtlasPacked.projected data27, LocalSafe 3215 3415 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data28 : Nat := 0x4000180001805c0308708535352000080808080202580724540c22b3a224e88b333e8cc223e8ca0f28980c22f0524e980b402b542a152a012a0201490a0308a788c32288c32088a220980524780c2292aaaaaaaab01405014390b28040c228e8c8a23aa8c8a23acae0b28c80c91d0308e188cd32208892200bc0b0a8c0c927ac8823248882220a70340880c9276ccb22c8a2288a50202a003249aaaaaaaaaab04740d0010324979fc3f0201a02ac965164930a24944c84a202104d00185240682295aa573158260e8520995400615a5266dd184102a10e0a149019367e5414050e02a10c064d1dfff3d4c0b804b530232
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom28 : ∀ r ∈ AtlasPacked.projected data28, LocalSafe 3415 3628 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data29 : Nat := 0x2000408001022c818439f00000003c000060610e5c00038000700b80610e1fffffc00000b00a48d9211118846640999112045782924c0611530550055a0542a5402540402921406114f11964511a6451166510c1650f01845255555555555380e02872165078192020611c74e855295425502561401a0640648e828470c666111044511145e05854606493d644519a44519945b05a24406493b7659145515655281214781a0400649b51d7459845994f0385301e4ce81a06bed555895556021288c0493080681ab5195546555400614901a04a57a5588559207951c2e8d00185695d1e6471143658102a124064d9fd5e54940e168c585860c064d9d04ed38173
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom29 : ∀ r ∈ AtlasPacked.projected data29, LocalSafe 3628 3854 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data30 : Nat := 0x800000000e0000dc0610f104801200400102301843b40000000002aaad40c21d62060408181022c818439f8000000fe000060610e5c0007c000f80b80610e19888cc446622a0610d9554aaa554aa60308699e1e1e1e3e140610cf519645115645114655300648f0184526028155555555020281e06480828451d25050505852504045006819019250d445911466511144e01a04606493d644519544559145381a04406493b55595455156551e0681001924d56591759177530104cf01853a0681af95c96b57958c04933c0614202a06ada5414050500849340061529c7cf900185295d116651261618805a324064d9f95b5455161218e01a10c064d9d555528404142c06851704d538177
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom30 : ∀ r ∈ AtlasPacked.projected data30, LocalSafe 3854 4094 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data31 : Nat := 0x4801200480922301843b460c08183020659030873aa8000000000000aaaa8000403f03240c0c22cbc001f8001f81700c21c2d2d4d0a0a0a0202828282960149150308acaaad55aaad53018434c15405568554a55405541006485018453c490410412410414515f81a0300649498ce63198c3c0c918e8282829282c2828ab0070ac80c9286a22ac8ab32a88a2700d02303249eaa2a8caa22ac8aa9c0d02203249db082928a0a2c294070a3c0d026ab2c8baa8baa980926780c29d0340d7ce67320030a5494a9d1aad930542801c2a10326d2cacaa2a9c0342180c9a3aaaaa90a030c580d0a2f2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom31 : ∀ r ∈ AtlasPacked.projected data31, LocalSafe 4094 4349 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data32 : Nat := 0x1e00000007f0001b80c21e249212404901244603087680000015555555a81843ac0204000000001e032473fe000007ff0000c0c21caaa000540aaa8000002aaa801740c95c0308b0cce666733331503086ca8888aa23322acc88aa22bc0c9260308a994aa158ab410aa100a96980d00a0508200c939e24820c20928a28a2cafc0d0180324a4ce7319ce61e0648c74d494969656545755401a0600a159019270d445591565551554e01a04606493d505549549558559381a0440e493bbb766cc781a02d692d249e030a57b4ac2a2a0a810726800c2a520aa800aa44c150a1032692acaa22a9c0342181c9a3a23308960942280c322f4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom32 : ∀ r ∈ AtlasPacked.projected data32, LocalSafe 4349 4620 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data33 : Nat := 0x3e0000003ff8003701843c492424949252498c0610ed000000004444644446444444444a81926a06116b05408542150854005401500540f0192b2061167fe00003fff80018184397e007fc00ffc2e0184385a565654141515150505056c01922a06115954a854a950af0324698f03c1f07c100648cf4936db6db300648c9415054959585495855202851e06494749456545654545655401a064064943555aaad4e01a02f525b6db69c0d01768a8a2a28acaaa500c28f03409ada5b4b3c0614afff00002064ca93554215521c168c981a142064da55555482160e18e01a14740236601104ad38175
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom33 : ∀ r ∈ AtlasPacked.projected data33, LocalSafe 4620 4908 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data34 : Nat := 0xa496925a494926301843b402aaaaaaaaaaad40c21d64a812a842a10aa42a802a00aa1e0325640c22cfff0000ffff8003030872aaa81552aaaaa0000aaaaa805d0325700c22c3ffff0000001600c91b222208c8a22248c82222c950340bc0c92a67e1f87c1f04019233d594514516516514595f81a030064949595054551565695154601a01e06494755555545664446645401a0640a4943d55eabd4e01a02f565945145165145480615381a04ed696949280614b5b5b6b6780c295eaaaaa04010240d0810326949f8fc840c994ab32a88b0d44280c322f2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom34 : ∀ r ∈ AtlasPacked.projected data34, LocalSafe 4908 5214 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data35 : Nat := 0x8020080200822a0648eb3c78f8f1e3e3d640c21cfff8003ffffe003030872aaaa554aaaaaa8002aaaaaa05d0325700c22c2aaaaaaaaaa801004010040440d0580324acead5ab55ab57819234c15548955485554055564c06804019253d555555516516514595f81a030064949204204004300d018e8ca2288a22c8a324b0030aa00d0286ab332aa8888aaa2f00c29c03409eaaaaaa28b2cb28a900c2a703409dad2d2d6500c296a0148888c888a60542600c9a5fffe00040c99522aaa4aaac4c0d0a1032692fff8700d093b20932850b0e200ca22f2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom35 : ∀ r ∈ AtlasPacked.projected data35, LocalSafe 5214 5539 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data36 : Nat := 0xffc0000fffff00dc0610f1555555464444644446446464464a81926a06116b15509552554955215585561550f0192b20611675252525252525f8192394080555550800200555554009b81a0ba064961ffffff80000b00648d9511546451115465511544a81a05e06495315556155561555095559301a01006494f3c78f0e1e7e0680c979e71c71c300d018e8ca2288a2288ab2ab0030aa00d0287fff00003c030a5ed294b5a5201852ec119111191114c0684c01934bd55555540a0481a102064d29151565655260685083934969691606189d4b6200ca12f2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom36 : ∀ r ∈ AtlasPacked.projected data36, LocalSafe 5539 5885 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data37 : Nat := 0xad6a5294a5294a52cc0c21feaaaaaa4050100aaaaaaaaaaac011600c96e0308b8800030202202020200000080808170340e00c92da80a0280a0290200a0280a02c0a510340540c92d620b092820a0c20a082830a082980340780c92ce22c8228c22892288220822482280d03f0324b281ffe001fff05d032470aaaaaaaaaaaaaaa5c1705f110340dc142d80324eca8caab2aa8caa32a88aaa540d02f0324a9c8888888888888222222140c2a60340a7caa80aa02a80aa90aa0f030afc0d0292f3cf3cf38601a031ffff8000780614bdad2d6b4a4030a5d8c282082820c3220542400c9a6aa8c8888c88ca60342600c9a5eaaaaaaabd640243090342040c9b52aa2223222401c313034292d2d62c0c313b228b2940f48200ca22f4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom37 : ∀ r ∈ AtlasPacked.projected data37, LocalSafe 5885 6252 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data38 : Nat := 0x222c8a228ca2288b2288a33088224c83d40c9330308bfa02028080b021280a0a02c280a0a5d0341600c92e25555555502aaab8032476c6318e739c6318a81923ae5141058614505161450414505c00e14f019259d6969696b6b6b7e0648e50215555555088895555555225c0a16e819258555555555555555554e83adb8285220682c019276505050505850525050505260614a81a054d44444466444555191110a0615301a053e5541556d55f5569550604931e0615f81a07245525585515515595556124c601a051e4c993266c00c2987ffff8003c030a5ed6f6b5ad201852ec4145041658615101a120064d35555544464465301a130064d2f615b5e57942a165080386120685a900495a0273
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom38 : ∀ r ∈ AtlasPacked.projected data38, LocalSafe 6252 6642 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data39 : Nat := 0x44591445194451166511465114455957a81926606117f9cce633198cc66b00648f1aaaaaaaabd5555c01923b639ce739ce738c540c91d728a0a2caca282cb4a28acb282e0050a780c92cfb7b5b5b5b5b5bf03247290aaaaaaaaa0442aaaaaaaa1370341740c92c31ce718c738c440d01b333333377772a0680d355511119911555566444281854c06814f605014a58501425a14880e84781855242aaaaaaaa4030a63a492828a0a282cb0a641c9b0030aa180fffc00f014297a920b482c20a092310542440c9a7628a2828b2c30a880d09003269aaaaaaaa32232980d098032697b0ac2b2a4a90030c240d0a52b644abc502c39213480c0ca33b3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom39 : ∀ r ∈ AtlasPacked.projected data39, LocalSafe 6642 7057 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data40 : Nat := 0x1f00f80f807c03e3a81923fe73399cce67339ec01923c7eaaaaaabff555700648edde739ce739cf795032475f6eddbb6eddbb3c0648e75165516551455945594551655140681f8192594955555555542155555555549b81a0ba064961ce739c739ce220680d9414145656565654545454981852a068153e007e00fe0140c299f19ce7398c3c0c2993f555555552018531eeddbb366c00c298690b0b02c0a0a82838150b003269ea482c20a2828a4ac40d09103269d8a28a2b2cb2a2a20342400c9a6b1ce719301a12bc4449911451849420061925560155828161c18194474023ad011044d30175
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom40 : ∀ r ∈ AtlasPacked.projected data40, LocalSafe 7057 7498 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data41 : Nat := 0xfc07e03f03f01f8ea0648ff9cee773b9dcee7b00648f15555646446464455555555111192e0681c01925b565515455156158541565595455a20680a81925afbf6fdfbf6edf9e0324738f03e0f83e0f8280d01ca2222ccca22288893222888a2b80c2b70340b0ef39cf79ce79103406ccc6623311989818534fc03fc03f805030a67ce739ce738f030a64fff555555480614c7a4a4a4a499032661ce7319ccc00c997b66cd9b322064cbbedfb6ec801932d739ce726034257a8acab2aaa90030c240d0a53ab5690030c52ab04aab14080e0c0ca23b4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom41 : ∀ r ∈ AtlasPacked.projected data41, LocalSafe 7498 7966 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data42 : Nat := 0x7f07f83f81fc0fe7503247feef77bbddeef73d80324788003188000000c5c0d01dacccc666666666a20680eb673333999ccce600d01ce7e1f87e1f83e0a034072a88aa232cccb332accaa2228df0526dc0d02c2a4a5a525292dc0c29b33199ccce66260614d3f81ff01ff0140c299e3228c83208c23288d2300c98f050aa488d220883488224c8218150ab0326a3b208a308a208a2482500d0990326a1a4ac2b0a8a82a0a8e0342c00c9a7b76eddb322064cbba4b692d101a12d779ce7a6034257ad6b490030c54a88ab22a8a30728400c324aae4aaac502438e03440c0ca33b4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom42 : ∀ r ∈ AtlasPacked.projected data42, LocalSafe 7966 8463 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def dictionary : Nat := 0x162c58b0a14250a142850a42850a142851942850a14286a142850a142086142850a183d7a14285081dbb0a142860d5a8b0a14206ad43870a10350a142850817af0a1428607c2850a14202e5cb850a100b16142850802850a1428c0142850a14500a142850a20050a142850c02850a142840030e122143001870850a2000c2f42850800610a142880030850a14200166c9d0a1000b3642850c00590a1428400298b161430014c2850a1800a61428508004f9e2c2860027870a1420013c2850a10009324e850800490a142880024850a1420011e3850a20008e142850c00470a142840021c3861430010c2850a1800861428508003d7a14288001e870a142000f42850a20007a142850c003d0a14284001daf0a142000ec2850a180076142850800356a14288001a970a142000d43850a10006a142851000350a14286001a850a142000bc3850a10005e1428508002b162c2860015850a143000ac2850a100052a42850800290e1c2840014850a144000a42850a180052142850800254a942860012870e142000942850a20004a142850c00250a14284000f8b0a1420007c3850a10003e142850c001f0a14284000e9d0a142000749850a18003a3428508001d0e14284000e850a144000742850a18003a142850800170a14286000b850a1420004c9850a100026142851400130a142860009850a142000442850a10001a3468508000d0a142880006850a143000342850a1000161428510000b0a142860005850a1420001c3870e10000e1c3850c00070e1c2840003870a1430001c3850a10000e142850800050a142940002850a147000142850a30000a142851400050a142880002850a143000142850a10000187085140000c2ec2880000613e1420000308d0a20000184585080000c21c3840000610e142000030850a30000184285140000c2142880000610a143000030850a10000166c85140000b25c2880000592214200002c8d0a18000164585080000b21c2840000590a14400002c850a18000164285080000a74d78a000053a65c4000029a50a1800014d285080000a6742840000532e142000029930a1000014c885080000a6342860000531a1420000298b0a1800014c585080000a61c3840000530a146000029850a2800014c2850c0000a61428400004f9e5c4000027cf1a2800013e7851400009ed428600004f52145000027a50a1000013ce850800009e4c28400004f16142000027870e1800013c3850c00009e1428a00004f0a144000027850a1800013c28508000093249880000498e1430000249d0a1000012468b0c0000923428400004916142000024870a1000012428510000092142860000490a142000023c70a4000011d2850800008e7c2860000473e1420000239d0a1000011c9850800008e2c2860000470e1c2000023870a1000011c2851400008e142880000470a143000023850a1000010e19f100000867c2860000432e142000021930a1800010c88508000086342860000431a1420000218b0a1000010c3870c0000861c2840000430a146000021850a2800010c28510000086142860000430a14200001ebd2e200000f5e911400007af428e00003d7a14600001eb50a180000f55850c00007a9428600003d3e14200001e9d0a200000f4e850800007a5c28400003d2614200001e910a100000f46851000007a3428600003d1a14200001e8b0a100000f43850800007a1428c00003d0a14500001e850a200000f42850c00007a1428400003b767c400001dbb26200000edd850c0000769428600003b4a14200001d9d0a100000ecb85100000765c28600003b2214300001d910a100000ec685080000762c28400003b0e1c200001d870a100000ec2851c0000761428a00003b0a14400001d850a180000ec2850800006ad468c0000356a14300001aa50a100000d4f850800006a742880000353a14300001a9d0a100000d4b850c00006a5c2840000352614200001a910e100000d48850800006a342860000351a14200001a8b0a180000d45850800006a1428c0000350a14500001a850a200000d42850c00006a1428400002f5e346000017af0a180000bd28b0c00005e9428400002f3e1420000179d0a100000bcb850c00005e5c28400002f26143000017910a180000bc8850800005e3428800002f1a1430000178d0a100000bc5850c00005e2c28400002f0e143000017850a300000bc2851400005e1428800002f0a143000017850a100000ad585140000569428600002b4a1420000159f0e100000acf85080000567428400002b2e143000015970a100000ac985080000564428400002b1a1420000158b16180000ac585140000562c28800002b16142000015870e100000ac3850c0000561c28400002b0a146000015850a280000ac285100000561428600002b0a142000014a90a380000a5485100000527c2840000292e142000014930a200000a498508000052442840000291a1420000148b16180000a4585100000522c28600002916142000014870e100000a4285180000521428a0000290a144000014850a180000a42850800004a943840000254a143000012a50a10000094e850800004a5c2860000252e142000012930a100000948850c00004a442840000251a1430000128b0e180000945850c00004a2c2840000250a148000012850a280000942851000004a142860000250a14200000f9f0a1800007cf850800003e7428600001f3a14200000f970a1800007cb850800003e4c28400001f2214200000f8d0a2000007c6850800003e2c28600001f0e14300000f870a1000007c2851400003e1428800001f0a14300000f850a10000074e850c00003a7428400001d2e14200000e930a100000748870800003a4428600001d2214200000e8b0a280000745850c00003a1c38600001d0e14300000e850a280000742851000003a1428600001d0a14200000b970a3800005cb851000002e5c2860000172e14200000b930a1800005c9850800002e442880000172214300000b910a1000005c5850c00002e2c2840000170e14200000b850a2800005c2851000002e142860000170a142000009930e1000004c9850c0000264c28400001322143000009910a1000004c5850c0000261428a0000130a144000009850a1800004c2850800002244286000011221420000088d0a10000044585100000222c2860000110a145000008850a200000442850c0000221428400000d1a3440000068d1a180000346871000001a3428a00000d1a1440000068d0a180000346850800001a2c58600000d0e1c4000006870a180000342851400001a1428800000d0a143000006850a1000002c58b0c0000162c29400000b161450000058b0a2000002c5850c0000162c28400000b0e142000005850a2000002c2850c000016142840000070e1c4000003870e1800001c3870800000e1c28e0000070e144000003870a1800001c2851400000e142880000070a143000002850a500000142852400000a142900000050a147000002850a300000142851400000a142880000050a14300000061c2400000030a51400000184f8a000000c25c400000061262000000308d1000000184686000000c22c40000006116180000030851c0000018428c000000c2145000000610a20000002cd92000000165a8c000000b2bc5000000595228000002c9f1400000164f88000000b2744000000592e20000002c911000000164686000000b22c6000000591620000002c8b0c0000016438a000000b2147000000590a30000002c851400000164288000000a74c9000000534a2800000299f100000014ce88000000a6346000000531a2000000298d0c0000014c588000000a62c3000000530e28000002987100000014c290000000a6147000000530a30000002985140000014c2880000009ea450000004f3e2000000279d140000013ce880000009e5c40000004f2630000002793140000013c8880000009e3450000004f1a1800000278b100000013c5860000009e1c50000004f0e18000002785280000013c28c0000009e1450000004f0a200000027850c0000012528a000000927c5000000493a300000024971400000124b88000000924c40000004922280000024911000000124686000000922c3000000490e30000002487100000012438600000092148000000490a38000002485180000012428a00000092144000000490a180000023a9140000011d28a0000008e7c6000000473a20000002397100000011c8880000008e344000000471a1800000238b0c0000011c38c0000008e1c4000000470e180000023851c0000011c28c0000008e145000000470a200000023850c0000010e192000000870c6000000436a300000021ab140000010d48a000000867c4000000433a20000002197180000010cb8a000000865c4000000432628000002191100000010c6880000008634300000043162000000218b0c0000010c388000000861c3000000430a480000021851c0000010c28c00000086145000000430a200000021850c000000f5e8a0000007ad450000003d5228000001e9f10000000f4e8c0000007a7450000003d3a20000001e9714000000f4b880000007a4c40000003d2220000001e8d10000000f458a0000007a2c30000003d0e18000001e851c000000f428c0000007a1450000003d0a20000001e850c000000edd8c000000767c40000003b3a28000001d971c000000ecb8c000000765c40000003b2628000001d9310000000ec88a000000764440000003b1a30000001d8d0c000000ec58a000000762c40000003b1618000001d8710000000ec386000000761490000003b0a40000001d851c000000ec28c000000761450000003b0a20000001d850c000000d5a940000006ad45000000355228000001a9f10000000d4e880000006a5c5000000352e20000001a9310000000d48880000006a346000000351a28000001a8d0c000000d458a0000006a2c4000000351618000001a8710000000d43860000006a1c2000000350a48000001a851c000000d428c0000006a145000000350a20000001a850c000000bd7940000005ebc90000002f3e2800000179f10000000bce8c0000005e7450000002f3a2000000179714000000bcb880000005e4440000002f1a2800000178d10000000bc6860000005e2c50000002f162000000178b0c000000bc38e0000005e1c40000002f0e1800000178708000000bc2900000005e1470000002f0a3000000178514000000bc2880000005e1430000002b56280000015a914000000acf88000000567450000002b3a2000000159710000000ac98a000000564c40000002b1a2800000158d10000000ac686000000562c60000002b162800000158b10000000ac586000000561c30000002b0e1000000158520000000ac28e000000561460000002b0a2800000158510000000ac28600000052a45000000294a2800000149f10000000a4e8a00000052744000000292e2800000149710000000a498a000000524c400000029222000000148d14000000a4686000000522c600000029162800000148b0c000000a438c000000521c5000000290e1800000148708000000a429000000052147000000290a3000000148514000000a428800000052143000000254a2800000129f1000000094e8e0000004a744000000252e300000012971400000094b880000004a4c400000025222800000128d180000009468a0000004a344000000251a1800000128b180000009458a0000004a2c400000025161800000128714000000943880000004a1c3000000250a400000012851c0000009428c0000004a145000000250a200000012850c000000942840000003e7c50000001f3e20000000f9d140000007ce880000003e5c40000001f2620000000f91140000007c6880000003e2c60000001f1620000000f87140000007c3880000003e1c30000001f0a38000000f85180000007c28a0000003e1440000001f0a18000000e9d1800000074e8a0000003a7440000001d2e28000000e97100000007498a0000003a4c40000001d2228000000e91100000007468c0000003a3450000001d1a20000000e8d0c0000007458c0000003a2c40000001d1618000000e8710000000743860000003a1480000001d0a38000000e85180000007428a0000003a1440000001d0a18000000b97180000005cb8a0000002e5c4000000172620000000b91180000005c68a0000002e344000000171a18000000b8b0c0000005c38c0000002e1c5000000170e20000000b870c0000005c28e0000002e146000000170a28000000b85100000005c286000000264c5000000132620000000991140000004c68c00000026345000000131a2000000098d0c0000004c58a000000262c4000000131618000000987180000004c29200000026147000000130a30000000985140000004c2880000002614300000011223000000089114000000448880000002234300000011162800000088b1000000044586000000221c4000000110a38000000885180000004428a000000221440000000d1a3000000068d14000000346880000001a3430000000d162800000068b10000000345860000001a1c50000000d0e20000000685180000003428a0000001a1440000000b162800000058b100000002c586000000161c70000000b0e200000005851c0000002c28c000000161450000000b0a200000003871c0000001c38c0000000e1c5000000070a38000000385180000001c28a0000000a14c000000050a5800000028528000000142920000000a148000000050a38000000285180000001428a0000000184b00000000c248000000061200000000308e0000000184600000000b2480000000592000000002c8e0000000164600000000a6580000000532400000002990000000014c700000000a63000000004f2800000002792000000013c8000000009e3800000004f1800000002494000000012480000000092380000000491800000002394000000011c9000000008e400000000471c0000000238c000000010cc0000000086500000000432400000002190000000010c700000000863000000003d2800000001e9200000000f48000000007a3800000003d1800000001e8a00000000ec900000000764000000003b1c00000001d8c00000000ec5000000006a680000000352400000001a9000000000d47000000006a30000000035140000000179800000000bc9000000005e4000000002f1c0000000178c00000000bc500000000565000000002b240000000159000000000ac700000000563000000002b140000000149600000000a4a000000005248000000029200000000148e00000000a46000000005228000000025280000000129200000000948000000004a38000000025180000000128a000000007ca000000003e4800000001f2000000000f8e000000007c6000000003e2800000001d2c00000000e9400000000749000000003a4000000001d1c00000000e8c00000000745000000002e500000000172400000000b90000000005c7000000002e300000000171400000000996000000004ca000000002648000000013200000000098e000000004c600000000225000000001124000000008900000000044700000000223000000000d280000000069200000000348000000001a3800000000d1800000000594000000002c900000000164000000000b1c00000000394000000001c9000000000e4000000000534000000002980000000014b000000000a50000000005240000000029000000000013000000000088000000000400000000001e0000000000e00000000006800000000030000000000160000000000a
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def witnessWord (code : Nat) : Nat :=
  code % (1 <<< 12) +
    (((dictionary >>> (45*((code >>> 12) % (1 <<< 10)))) % (1 <<< 45)) <<< 20)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def decodeFix (width : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, prev, tape =>
    let n := prev+tape%(1 <<< width)
    let w := tape >>> width
    let row := n + (witnessWord w <<< 34) + (witnessWord (w >>> 22) <<< 162)
    row :: decodeFix width k n (w >>> 44)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix000 : List Nat := decodeFix 11 40 1001219 0x3f40cd0201322256812cb6035aa22909a014168378f805843803039be8028400072703e012a3a030c9f800c68a40cc88c500306380291147422c00081750d501f0ba0562ac4602aac4060889280760b0089d486c0845d0145831710fd143e06b6d70366a80668b2160761c8070751dc03740002aaae98060d200c026e50281a40150e05c0d01600bb1e4a817d1c00d6c64403210c06290faf008098015c8038074430039dd6a81ecc80246123b897efe13e98756079aa01b22264a253a00330840cc0cc7201911a4284504e05072c87053bb000d54fb215026042a97658330010860d80486e0de0ad2b4390ba8a42e0bd18c0da278291aa6583a0850481a4cc0511d00c4ab3ea03221c000becf80b82402c800 ++ decodeFix 12 40 1023479 0x2421cc600512c6b01a08804a0218a01b8c903117d6a8134850203f043c1ffd906f0ae21819cae025075708412830140690000bd9801d144b402c99801207894807e6501220a8f4096b200730c7741142c0273e11cc0786e01411111804a3900f4e6954094690050ed8a00b9d50241ce2140f1ac00934831825a280095a99901602c02811d2142788001e4e00041849305e0361cc264c600c4831182344a00d1119941d8c701c0f009815a640339bd314294400853cc00022ab804746e0282499603f2d61383174009739fc0805a2a00c11129411702008162130435b507f02d11c09a3a0060e459c1701701c2be9940844700121cb400b9370242ca00c0b0770062a66580ecc80313543f40fa740040ea7e42d839076000 ++ decodeFix 11 40 1047209 0x9804e570034e7140190000407454d00905800c9608020c198430cc3640a61b01ccf64382109a01f1d07704dc2c10049a6a0c88080a2613bc0f7250308caa600e1620128414d03609c0241e14e0f2238298726580d05e0144e00d815ba803c1153603004803d03c500e3450158c31bc09e5c01a9f081072afe08aa5058048c9011427080080008069d4a980813500230d5d02b85c09439f7f02c0080a416cec1719a052af10981042e03e253920116fe01e6aa740853241a95010a12a2400aa0410419e280071511406d3cc0b0176cf04131803810cb01417d80e9981801404d01d72c4283aba6054f194c02d8e403c0935612aea83b872b3c0493d00f17a4284e59e00c234a803a77009584afc068ad015800 ++ decodeFix 12 40 1065503 0x2180a5e701c2734d41c00902f2b8b980884700211174c118c50131620b40f80900b3bad641309c0033b165c0d5670173a81cc1a88501539f0fc0709d01650734417e940426c6a981a14c0188913602f8d90b413579c341dc07d28816013c730020420fc0e8b401a9ffdfc0d82c00c198adc11ab003c55500805ca400839c0000686301815f0ec0b0630061e309c17d8c01f21f0580ae430111fb0481222803531e16c0c88000024ce302fc6e08f0c311c104b600b47d17c0f52d00f3634700500100b1710242cae601222b2141396f03b3fc79c2504605e1a7b3c0dc88005027b4019980039861358295460650ba3bc0b44c00d24040423d0105d05407018aee0400a834c1f4c604f04e49c2294c06a0270241a42601c000 ++ decodeFix 12 40 1094063 0x8a82005d04d12321c1b89503b294a640ec8701e20d2141402d02f2acccc0c0c501259d6a82b0000333d5b441551c04a0fc994160c803a2618ec1d32502105a2f805885003594360031dc0060780080b0800062df36c276950701119940cc02013138a583640a06635d218128600177f80e41a94c04a0065980fc590202588a02485e03256d024064df0064562a4246b104124fa9806a28017267084324b40a316586c3eb4000a2223a81000200015f53c12ea80410128840d9b501c1ad6a8160ab03a1b3b981d80902923400414fdc00609600016cd702e2bb1e0162a80189900e8261020453900cc29d7f09a14a3a42c8b50403068fc0947801a0c66d00768301214a8a011cc503a01509c06db401106616015ab9036000 ++ decodeFix 12 8 1118864 0x2000656f0061cea9c0446400e0e74dc0dc42015813408098520134ce270144170110ea8e801b02003372028205d301e0511642356704d000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix001 : List Nat := decodeFix 11 40 1125680 0x3bc188f003d7b04482e98e020357b90b621410c1e476126268299680b00cde700c3009b02c8c00995fe5c07d4e003c0610a03f148092a31180905200e37f4704c2d20ae332810950b00614eaea05c26808848a0c0f8a901b7d4238499b000cf855c01840801c305b409462802c6e0a407535002252540533aa098655e603574c05ca504201ea100107b35c0f80202b456bf02b81405524b6a04d1f00742a59e104230292e509c498c50939780183e454006c6c6406f774009e79e2189420388d20dc11b810061f8e101e32c01218fb9062130041ae8c80b83181492638812cb3014ca29a826df40040542c08c1b8099680b00ccd90030152781aa440172171407c9e011824d970721341341808408023806800 ++ decodeFix 11 40 1145741 0x240a8630080420487d8c60086b41907f0cc000ed3a606e2700530c0a406b83018271d785a8040f0834780310b006cc795006a160051ec35c1e0d80275d600811efe0321f8860c12501d0210020ad1d80e027dfc0413500d39d0d8138720344514603599001c9c09a0aa260042cd1a80d15f00b1860004ada20ee86694054dfc1045e83603f62801111e681e67501c18c2681f05c0160e4000eda980f54e83a0f2050298428a427801021036ea07b90c09012c3a0199680585596c05b2d007b24dfc1fd1d0707387884f83803e3300201d9d004906a9e246ea00e0a8dfc1cd3703619fed80f90c0252d8460872141155a83a0a2e201715f5fc520000557e02102425202ee64850712200915c00025c42828800 ++ decodeFix 11 40 1162373 0x1f41ef0d05e768e985f3841682b88706c59809a0a0a40ec000048274101004003f25e05040ca403c63c85047b3c0560a0a606f9a00b9e03140d4400152cb1c81da3a03de30010ae74c290fd8361700002398f9d81305902607e2301810a00440a8300819001d18d9207725018a0d02813d8c03d6360000f10c02841564102218008c489c10c4303c8a56042d42804a0d316028d2c0887e04d0316300391b82c0d51400540e06c1000a00d78c100539560b01e1c30f81c82151e8940625400758b18c160090253ae78039812032fc27f0dc9d0258259a80c11d0193b11300daa80092d19202cd2a078199aa04b510078930020cc318198485301305f01345c390771920226b42e0723180c88587211c00007000 ++ decodeFix 11 40 1183037 0xb980d9800234c2970353a60ae2dc5d03cb980a4bd6940bce180205435c0f88001422f0483c4500b42dc8705374c130499d8025730003302a0148c504d150a68595080244141b06c5d40181088e0b15a81a818dfc35c850b807eb382c8080322ead003e1a40af7686e1df140180de0b41568100741aac84f4560685401d0bec80104362060c80f0120a50a81349403217b3205e45604cfe69e07a06c160afb881722c009bf0bc00f06a0060a39982b90a04a1537f0e50b01280492a0a29f01d8a2d000583f0132224e832e80010ce60900b0240079183602b4000383600047daa0005d06280fa980242884606a1080557d0c81041d027971000198850193a26b80c2fe00b9081d04da7807c31fb40e332812000 ++ decodeFix 12 40 1199798 0x49c2dae50592ca1940465a00b084bec0f83b02185e0040b0da006015f6411efb01547a5a03be2901d0f0c900c82c02f0210801e4b70531143140705800363c4702cc090133390041e87204737e0080f4bd00f4474d413baa00b1380f01908501b1b9174076ad00f054bb80bc4701f2101540822b0120ed0c03b0850930cca401183301c12ca9818c770330602141983f0330dbb94140390200630001381b01b1383840ed6601b0fc0f012c390013de1e0165f904c08421418c200162b58a419e640350d21641b70d0420750241657e0461140cc08d1d01609953422b7f06521c0f006ae501524c35c1a0a803746b8a413264049183b401b4c8032333a101380002e1711300bd670100f0320042020020361182d400068000 ++ decodeFix 11 40 1219118 0x480102ac00f5ac370328980305f57e05b0fc047bee1c0402c0000218240a77302635a4301c06000a6c228027dcc028b285c088348089592541f49300f2bebf01701204830c0007870819c9acd6082430020ba71026400019372a601d07e0343a8200402ac03476cb41b8168532af17c1089500face1682885805c444b209d0741402eb840860900e0365302040a01e10e4303c00008b0ede609c21c00c6938405d4a010815000135aa01f7920085e1fe0f80a9ab06e408191260803024983a35a37c0701d003307ef8303ce08422b400481780687f8ca0a7b502183f9480c05801da2d1c81287201439f6a02c79c08c3da980a03e8180485981f47d02f30c8c0144b003054f6a016414030faca606fa0002800 ++ decodeFix 11 40 1236023 0x65c36f940818c41d059d280d22f5ab0573a40d431868067cc004d670281762a0102280002f8ba0407e3730b06ac0fd0f8780fc8201a1290fc0493500d894a78150900108104c05a16009ccc00018fbf81428b8ac3f1e70432b8638364ca04c348a80941f417acb90c0f00482286679c08a5e00f1398704923a07e4c9e70154dc0218f00017e1c81f9bc1f40f54c02f2221604601204c0f1360765300a4b454004c0480e1567b81783f01e0722603901201a0fe76034a8006e4ac520de3b82829435c2002f02d77ab481c9ae018804c51058a03e06610a16f99842b7213008a2901d2eec00188ee03649b9806c2180a57b8d20bf14006899b940e5800161ecb1015eb200815283061b940d12f07407800004800 ++ decodeFix 11 23 1255763 0xe981f0dc042468c5049e4c01a220720f27802314a47822f4003b0cc2e81c8820263c16802c74c06410da20b49f0128158a823b7f06b39d4a0535700a66e63a08a5a0054f31e013ea7036abb1200ed5d00452f2c81ba5606abf4c504b74c1047b0000326b8035d006c164a900c1264281f90c01a660090201a40485438403ee980931513061885053bb80a00e04002c4984c0ab024178c30ca098f3016000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix002 : List Nat := decodeFix 13 40 1267835 0x1b8070040162ee0bc04d920048dfad10e41cc1c483a6d01686603e02a0005206e0ea0420a4031140038714d7051e6802c792b302161a07e10e13c0de2801795e802202348658a812c00b14800421026010aea03c39fb741aa2a0670f1a2c078e980b04442012874c020132000425ca0a8024b3c1c5ab0211d710a2a63b8830c24200380040147bdbf8704b80fa27c2640c8580120f7d0a0420e00f0b28a90691a40582231503b8d20101539701b18e0460482980981181c8894d806840815417a048358060c20e7ccc1558e0381d88002171487f07d51c08f6581083aebf8270be04822e168224ef06910810c206f30549b302707913414c49e4285109c04406f59803b8100433323c078ee80e003c2102d40800041b3a05485a10c000 ++ decodeFix 12 40 1295066 0x59827b2404e2401341065201ebdf0880e2b8008774d2c1a0b60376a82d415c3904a23d13c151aa00b261dfc23cc503f08a4dc0a9590172220800417e00f2f4d2c0fc5d01223a8a005c3901507b968058d900c19800011a3901c2b58042282e0350785fc154c903742c55c4e8591382017080ac2e00b0210701005900d04240812859008345000184e204b0185381d04000b2528a00d9f90234e659c185aa03e12609c0cd1c0133a286c2045f03e42f9c42621b07a00c0b445cec00a0579d0119aa00927314c174d90221bcdc83ca2907f4838a8210390515a921813e2801d2b50b8170270299991902d6950aa4354d41789e04b3fc0a8238c50041981741ec390511111bc2772403f0bdc341cdd303616510c26040067000 ++ decodeFix 12 40 1324139 0x2180a00000a1658f81780904b11a1605245f1033a84681738000939c86c0ce670266ae1181914f04e1b31bc4e96903a0fc1c82292906a1382701a83b02a0480a415dfa00a3960001c90503f3ae13021c0103a11474c15d7603707ebec17c2903f03c0f02f40a00f0db1741790f04b3874e011d7f03a0f67b41f59801d0d85d803c9d00210b5f81d22b02b1560e4030990063090e41944001a2c170c3ac7c0de6063200cf2401c04e20416cdf05131e47018c5900303c04824c3b0390ab86c3c8010b2b52088220c306a03f6581f00105635d9900d4d40076421f00354d00038100028c36029111a581dc4c06a0bd0b41facf05b0c32e0055d400828588412fda00b17730c0e0730070d20000fcc501f165d0010de600c000 ++ decodeFix 12 40 1347239 0x26c178d703e07819032c6a00116b0b405d660152199702108601116e0cc0a4a201c02135c0a0340080811f01ee2804e20adfc10de60391a731443c090d00ba08021c0907871100822dfa00b2cadfc264c50563240241ce2901939c408170460361ef18c17dd4052015ae00d90301911a1643845806b3ff0e4095d30059d89d01a14e005099970079d401475908c3353704d2226600dc200151268a41483301239cc9413c0001d3cf1940bb330140e1b540c8bb00f2dc9741003f00db282d81825a05d05d968170880391505300642c006147be8235b50021ec5f81345402d1f2ae01602204a2134142300905928253812c010012645381105d0110843c01ad1c03e15059c1538004b3006a82048701e2222182d854083000 ++ decodeFix 12 40 1372850 0x2d40447700417a5301b1d402640bc5c18860060282dfc29c270281c235c0bee502035d4081a4d303c08a0240ee5801e111b9437c410902100240bcc30222d090c1fcec06236c2a0100000328d917820c8707c2a38a02bcef0901261682dc3b0153391c82908608e11d0d027dc204d12931815bb200605117c6a8861550ea5383f75900d3a28242170e06735dc8c26c8705b2ac09c150cf04b31e4740e43d006042c941044c021363b3c1604103504e6581c84e05211721c0f94d0345402a422c4100b00f3bc16800045387be8159040062bb8a017f3402d5f43600bc390105c70a00911501b06959813d6201032d02428d410361f521c39dfa06512653823c8604217d47c2f0860760300002d8720492b58a831cef05a000 ++ decodeFix 12 36 1397153 0x450058c50097ec4d414d660062648a825b820631024bc1b8c502479b9d0028200071fe9a40c83903035714c0ba610147b62fc0d8c50292e5824114580384e67080c05802268d04c070b70162796b022a6406511796814c4c0232709682184c0635ee9680ed7e01404e2d8764090a64ad74c2577f05aa29968184bc03b4596000f5d4030150a701412c00f129dfc08d960191b694422c0007167e09c125ac03635a1481ee280640c63183d8210360240240982d00c3871600bd670227772d80904600e24917c1411c04259d004471030a928b2d8509c20a23005983400903d366cd02d7250a80a83601283300a1118a80c47701b1744081508604b000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix003 : List Nat := decodeFix 11 40 1430201 0x670228020374c8a601d07e0301177307e79c1c499206066010134599102e0870a5e05b5017c8600467bb20aa1f416351186024d500689c130288580900d21d04618c067ed88902e658090ba0b205629010a49a281405200da02e984489a0ac0546301a02406016b84148628074f29143b37f0a32e834824a06078151cb0ac6d41ce20c522f0638429bc2002d40004abcb0501f75e022108200a31dc0a51a0e40f31481c92f1b81751c0301a526832bce0b05c6a202e8a40ae823cc15cfd0520c30b03142d0455342f02906c03e4e00910d8a0348168c614dbf84b63c3bc1701b0039ba3b82c64a00eff2280e8178020acc56036cb008a461740a459023055d089096a06332093051598138d201215601010800 ++ decodeFix 13 40 1456835 0xb02d05804b11bf82035c780b85961b06474c0ec792b3837a9c0c412c8a00483c00d2d1bce12252038830d43025b44060e46b308b02416c07867c1a51f02915ace80d08f80c1e797f0901341404568e87f1b21e808a8a40f04c036106f0030a048b383a84d0403bc0482229c034eb406c0ba1304380308e12ac500da0b81f84204d02d8a404a0594a81800003a2a690c2e0cf06a0cd898158d60299315c308a1dc05d7eebf811a7e0389b116c0a8340081057d80644d007807b73027220028594a783166807a4680e8109e60221cca720a68f00304440a025cd001cb282c01aabe01417d21c4ac000d409c1b4097cc00208880a0e998000c774a78074500083871780ddd302807e04017444843863e5b0393580cc4e04f02cc94012000 ++ decodeFix 12 40 1492760 0x14c3044c0741680d4186280411aac9014c0001cc6f024301700320fc53c1080100f21021c33f330c04ad9d04e5800f60156ac11d6803a3874d40642c00616b000234d404d1c865c0804601f21f8b42504c01463c1cc1ee2903b00321c497250385d926417bd903b11d658141e704f11a0fc3948609a04ee04140c40220ba4d8316280253de35c0bc3f00f18c59833745090309dfc1e4c60291d78440fed60326516a808c9901c0de6a84d04c0de348a7c146a604e7fe16813033033093e0c335970720d221c420500f70bd06c22c770413fcdfc0f8a70315194780bd3002238702413846031c544782062801e24c7700ed970244c22000ce1b00c39c658370000431f88a03246e09c954ae00d94d02c4b33fc0b5aa000000 ++ decodeFix 12 40 1526282 0x4d43f13801627316008a770103f33fc079c200b3e1df844a440cd3872a822c000745a3c903600a0880cfa0c118f801c042dfc0f8da0117926a80cf7f01c0691303162805814a65c07cb601236f1380786e0141596cc0c80100d6b40cc142e00121cb8a00ad4c021111dfc0bd1c0201ada982591c01393f1541c3930400450fc158540292f41341e7140364ad3501a8cf0280e713c20c4603604e1541788602b1388ac2042d04b13b30415c9d02839f5180f1c20232a03140a6030092dce940584c0138b5124128d800a0a5d684ad961215eb4a40a80002872986c0b95900e0392dc13c3903012c4b81826a03208a5a0223730672227985c22810f2b54741f05b04304265c0900201b1ce930024020035fd9d819d66038000 ++ decodeFix 12 40 1555388 0x8a01404c03d0b71500ed6702e1b9d282011e03006f8ac190880312972741a8120483f0d283140a02a048658220170571117b40edcc00e32d3ec17cb501220da0c0a64a01c288e041cc2c0331140b01a5c30566f602407a2b01463f18c09caf0250ba0b03ca2806d08714827b4108b3697500fdc300d2f71781acb505e01b430123af047cb71202259601c2314780a29700a5948a0068200050ba530235810121ade68270530460a847024e4305c054b4418c5e0293f0d041243a01616500419f4104575c11c254340371115d80451c00e3f6dfc3645f0c31ce72c12ed102b22205c0d97e0294f89dc172940395eb18c53ca90cf0c31042d1c40343a81dc086640041d110007f8c00f006a1006b4a0174e60001897e00f000 ++ decodeFix 12 38 1583510 0x482280400690cc48cf0069216e083785d0541b00001849a05e74d174188000505d659c32a1c07536fc901662a03cb85a70195d50471862181bee603d5a91482307c0263c90cc069d5018006be824a940603480b00889d0100e754016d2f00e3571641de1c008420a582540002a1ddbac3ac630c10bd2900405e00f6f6da80e1960350811000ed45011291968048330101b959c2305a0190de1645920a14e2941c82047807e1265fc0e43f02c4e66a80ecb6031015a103b5720e01bf4781f804034315000375d40af36601002a640050218240c45200e4b6ec824e0901600f0e4334f00c07f27bc05cef00a2b8f480ab590070e45340e801038042dcc13c7203f5fae681142d017000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix004 : List Nat := decodeFix 13 40 1613510 0x1dc1080900f30959e0af140128595e702e1600445408e0188ee0223720000e6430362ada380c09b81f8da57e05c0000d81026b83bb8a0503484741dc010373288b005d14007195f7f04519005c588bf00d00800a291e941b9aa01e2c580c12ef30040057810be024205651a005d89a0a801edfc38d360398b269219314824c1d0340733bc1183317684c87e07219b1041c85d0405208580b8b4014955458098660194a3f878098b200c4e31ac281800200c90580502300508dc5905cae0119e30cc83b0040864dd54039c4d0184800b0134d60339f2dac056b54018762050351de06a7353c00ac1b01e6468360c5160178fcd9604b16c0504ece183981403206f6cc03c2c00238405403a6300801bc7807b21c1441ce260546680ee000 ++ decodeFix 13 40 1665722 0x4d419c0003a28b18c03a6a8082155aa0a335c2701cf050f954c1ba10500424d4e0130664520522d80b00a90b051708046257d501507e04e282100149620123c645a0a0a780e9d433302d130041ed827026b8806477d8a81cdaa02c0ae0122078687c95611e056d2c00c840cc014a6c03863c74c118040193cdcb6081a8007839c9407467017863c430330ba032090d282a4770261f985811a6b810198c3f0518a40452497d05d80012818fccc320590670fc1120741d00387396807000003c1984304f89e0c03d86ac200460720937b40705a80d0e7c0904683c01810837824bda038aa47e41991c03932ba6a0616480f82355801cc380246f043824ad000633302830a280220d99b2096fc8208cc1d302ba100855aee985d012034000 ++ decodeFix 13 40 1711397 0x8a00dc520172c70720c0b480f80fc00094598104612b384688e0fe333048147800240a81f210894818a822ea05e0b4138c6c4403487e02c24935c0dc33035088ace0c8348070259670631280a400c44030aee0a81e316015c0000a00aba62a8010a08870800b1c302383fdb507ca7c16c3098a035c3f0d54021e20b02c0128630000374d40280842e82826a0048c41303b433012a8486604773004839e740707081358b51686a8040101f81a40d45d0172610b0085a580e9230540adec81884da2403c8ba05851fe3c1fc1705004515208e3180291105e055a6409407ef303b09a0464868ec179e70541141ca0969b005851d1d0250b0068d09ec81d0b402e4532d4198500592ca0b60b91d80e004a2809b1740445702982d8a401c000 ++ decodeFix 12 40 1749050 0x22d960145f18a0149c404dbbb1301c45e00e1472d8454f10480872900704d00982b65c58ab914f1689d408b0f00f3728a039c280850547e46a9970d50a5b981f9ad0211a41740c5030244da0a01e47805309974c3603a00703917c1851e01e06670c06642006390118130f20330546581254103698465809a3901c126e001edc30711867781a42d05c48c4781cf6a03631816011b6a0290a55240d4ef0083ba0803befb08f3720d806a8300a02a9d01f46903f57f8a0279d3094ab95f8234f30121112840704d00362d02419dd501a483d00132e70497d75f81b6c701d04821817ee702d165200132e70269e765c18835010a3e8fc123de0257e38a02336a00978c65c359e70231383601d9aa02980d0840687c018000 ++ decodeFix 13 22 1790234 0x3f068c901144740000ebb801e0991f02314c0062880a409805019a3345d02840002a3108e014264010a713bc1c6210311cb0980127300187d4530f8148114a323480f002028a29658249f903f1861100851400809851c0864d81cc6c643046a3803e5e817434bda0c02fe86e08dc001984d40a0358a805d6b0e98250ee0902970043244f00323105a0e2a60020a16a207d94c10060c00832b280b4000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix005 : List Nat := decodeFix 12 40 1819109 0x5341c9e704019818c1824305004e6a80e00101a1e3530172b800c48311c03e4c002a71160165690262ca1dc17b7f02e1c8d781440000b96f94c11d3903a4410006055007e1a43bc1c45d06e28b3bc1600a0476e73182b38403906fb90142110023c08a04c1d409015640c25c9408a15f70825a2903c7207502f054003333540109c201017adfc15c5d01a16505c0c57f024150658144f004e95a00c1b209053ce10d429c1c02523a0d02fed00a02491681f16703c0871341362a03219b13c3c62801104221c1cc5d00c1653901aac40650fc1944ea280a70d28800cacf002372a98214f106a0ed14842c0a08bd80104106290344445f833ab907107e0240a62901c498cd02a46408961b06c18a280422970ec16d02011000 ++ decodeFix 13 40 1854851 0x8b41c09c0023ee8f2086f3014a6885d04e74c0ec09d5c02645a09203f000549c20f2139e661822c0589382b803474c04485e1002b9c602e2855740fab800424f1522180e0530e1f5a07d1640bead22601984e032bdc2040f23a01c02bfcc144cb0100499aa0c70800683a89c0ab8d21501ce1dc0835a0003ed4e80f00101b944dc2026cac070a3ed580e8b00203abccc1121b00b44d0b8192b300b0cccc60825680089defc86704e11c15090c278b008403db542742a83386b46e1841c81ec23ad08191ae040390a501096703f06f1b208a1d00399a5d50d40041504bd1400c82600c1e3b200c85d02001f8b0142c00158a803402b6ac0508108f0208c607c01b0b81a3730650b8a6e0e34a8170b34090a0dfc0758ea8e8b3550066000 ++ decodeFix 12 40 1896548 0x74c1243502922235c13b810446f00002440903b0c613410f2b00608a934210a403126140820853010096ccc66b8100a07b9dc14d050061f8dfc1a68402c0c08f40704700c0d89d02a5ef0990d21600ac4d0215f716c1e1aa0185ee40c20add03228bbec0d07001410b5c4120780375c44d40e87801a11140812d1c041b0d6b00bd9600200621c12b400185a353011ae6013a9593c05d3600862d21822d7e01e04b14c15faf027e070d8258690695eb1dc0f4d80021561740dc030150cc3e811c860052731781a4f00294324dc0b85d0047dd5300805800d111d280989501c3b1d6411dd50081ec1780e80900700f40c0313d0062b2dfc04439001add118209e602260909c2b1c402c5045342db940662138ec03d5b002000 ++ decodeFix 12 40 1934411 0x1d016d4d01b08111840a280ef53d968199d30161293681a8390485d9c900784600e2c11604c1c201dec71303b8280911f56a8200da01f6cf148485020f40d537c5437f14010e1001a32600a42f0600d9020160f08243f1660e36122700c400024405e4c189b60401868a011c0101a75022429c09025165ccc32d68071483a140e1aa01a31e1600c22a00264e3881a84804a3cf90c2cc0103600f0281b7340003c6014215470784179143b1c204c48cd641cca80691657080e81e025342aa41814705f4fe758095c20071924700fc400124dd3bc29afb09938717410a760025a30140f8c800b150d640c54700b0aeccc326a70c600f40c0f4170020668a40aa9400701ec340be9400218f6ac2077f03b12600031b5901c000 ++ decodeFix 13 40 1967612 0xda82546401a36d8360d22300b01750b02535c068198a601b8d206a3f66001356602025ca060790d8048120020e379c3584db1403380007018fdfc08cd80190930c60dd6900887399e01cdfc0181f8008265be0780ff2182f59e0020817021756f81a808460074e040d00d3ac83823a04009c1481744e0101068c612d1703491a21b103dd03705221d82b8ba0152b41ac11ed00270a3ca20d22b02306e4010474d406898a4b028d7001606921c0c04d0022aaa980ec6401485e84601b6a80112df5381b86801457c1181616802552c8280e99a00a06300008e4f40ed338b301a08003c2a000027bd907102d0981ac1785482dc86020b240081b023026d9e0442d600436b820d8088ace0c27682a0c306e02e7500445235c01fefe01a000 ++ decodeFix 12 40 1999685 0xb941028900f4832501791c041495ea41400904f087b600c6da01e111aec040e20025f75a00c61a01b65175003c6a00203cdb81f71300f39c0b4088010101059d02e6e602311d12016b220252ca7541344d00005d77024f9a076945e080dc550152979e82a6850090fc6a81cc6e06c0422184780001e4201a86517e13e2974700608700533309c18d1c04318ff1c0ca2900034b5981ecd90713b75302a23a08ac5d00422cc700b06602824c0903962779c1c09d0023de99c15c4f028690a54120ef02a6902181d45800a2bb798230880461657a06285d1750151802f99707e1202200f9030340660fc1b2c10069a23503786301e2af0242622807a0d25301340102d1655fc2640102639900016a2a0584c521836c05024000 ++ decodeFix 12 22 2033432 0xf6c0e53500c74d2a03222c0aa21f5fc270460230f05403a5970560fc0241668300919be001353d0326fc0083be1b0623725f81e86001852865c01c4700551f1482cc5e03307510c1a83904830910c1926403e0931a40e9c201a3c93641506902b0660e41315e0192b802854c46006384798258520434ec35c1644d039054aec1da9302905d1180694e01830300010fd9006fffe0824a96060000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix006 : List Nat := decodeFix 13 40 2052221 0x1a41200a0151741de0d4270342afc581897e43253f2ea02a80206e3c66b037d4d06031f8000a9c0025b5c69f010e000346f6320688a605d59f9980559900809d8000cd0d81307ed4c0f27083001a4eb03a9900aebbb17424c4f0462ca330186f30118b94530471600145e8bf0450020d406321801aa200346386e01e5280111282d05a2d4068463bf82d898042774174093740042d9452118b302310514c0bc1dc1a45762c0186fe01a7a10041ce5a05c3faba80d46b80b90454503bdfc02c7932f8568400e038700c1ef9806b19823801cb380225219707100c190894cc01c9ae01815f7a0089aa00f15db0207c01005818c530d538805c41a048408060960e71a8396290a727498e0e9920170bd172031dfc0069408e027012088000 ++ decodeFix 13 40 2109677 0x7982bdc209038a25e0648e00f8a5c5d09465812c4443485b3000064f500451de609a106c521361382d9e1afb0495cc0703c64304e87e0a017790c405c30b109f07e0928e0148d384d0542a00784444504481208608a1b80b99401107e0ba0820481f04fac401c1780643183981b0bc006e46c341107703407f8e408a2c00389d88606f9d40f617881030648084d32e0c1211d02a4b94a60c4120080150870df8a42b45640083adf407003300c2648803301ce1a0901700d0739d505d4140401329a81cafe0184a4b981d80a0293498be03aac8010e1c7004e7540c4e17c10928b00b0087b3c1256600601fdf605e43001034a2b07aa3415c6e417866f0207e411088170860290bd6d41e91604d95cde90873fc11c02a1a8bdd06182000 ++ decodeFix 13 40 2148449 0x7101afb40110d0f300843e80ff7d07203db400bc4507303110e0ba1479140c44900e0d6de60de048092838b501ab5c05c02a3b84dbcc0a251f7382a17f02841a5081caa0832c320001986b42606f77681b3a80461ce0e80f80a00b16b6fe1b84004306f03811c1bc058af86c8798a40180810041157f0051edb861782c01b02668001834c0545046b81807e0205945981c80905f0fc4c80e030019046baf01ac3c05c834d682eb540840e70a0239ad05b42a88c21a9c0390f25b401ca88030e7c5580f35a0287d71001e8460382b6b2e036218073a08b708c21c1643f6e103911005aa02b9c25c030280b5e1a06cb481628399608e1900102fa31846c5a0e43b73005536a0c40d98040ea3c82b8ac83a03d5f8040d271481f228016000 ++ decodeFix 12 40 2201645 0xa80d81b0030ea5980c45d01120a5f80b1e9019d0b1a427d360200e721c12c5d00107e57c066d000691b0041810401f9ed0080b274009555a9c2aae507811407811e9e02536300408e9e00382ba580f60a03063c1601804d01f0db0d40b85300438190c1fced02240500840c290368eecd00d04c0211ad65c0761100219b8240d2740110960d86183a086156dcc1d169071c09ef404b320100bd1c81a7bd00619511009d3601a43b1202a6a70432f40c44b166019b6a6a827b7f04e68135c07c7200d612c9006a440170b4d2c2e96701a7f5218190890315c1f84174c70426121741e0520459eae004340906d1ad6980b3e1026ab6d2c2100b01b0ea02c04e74009eac7e41700901652e0243d03f08b0e4004144b503b000 ++ decodeFix 13 40 2251112 0x798055c2008007efe2182e8449e482905b35c0102224407876413f7616581185f0330318d40e46b80f839d350b41b825046e020428e808ef723183002b0000274b4150a681d141c4e0465a00e530802024f640583db86c18afb03d18ae1a098cb8018cf30d0433180e452e3c827c540602d3e00385980416ff56a1061500c9bb44708a08c15d12e2002b3ce02c0ba0ec06de700e07f89a1d0d60341b54200fe1f40042ca1f83123a0201c80d83c28308d003456154a684a898505051e6002cc90f389885a0b623aa0c1f3a20194ba91006ae200b8e04fc08e5300ec60c31851b541061adc385699810714109809a04819207c5e04b60000431f1485d2fc0ce5582a0094400183d993c06cc500e0b35aa0470b40604a4fc8490b603e000 ++ decodeFix 12 13 2300681 0xf80cfe801616521c2219603546e31c3fc7e07f333e984928306b4c2120118ef0332010fc09e76018660e000e8480275941383280b06819509c2045d0014111a830102060ac274c1297800817a11823dc10421cb5342ac7701e000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix007 : List Nat := decodeFix 12 40 2315426 0x8a4260460270035945f02d149294a9820d040330e70d87bc0b12287cbec0b77800f3a28ac155b40173068701483f01f438b3c0be83002ad414c343ba09247a12c1e37f01564e8dc0749000f18fc34151220011ce40c20ea50394322181c6970241590241754e0100a87080bd4e002660408042f900242f02813adb0440e7160222e50782760fc3b56709f31e36406ad70173429681f5960721290280a7590266a22b01102702eccc5343040503409fd6435f420b8348514069d30050bd1040ed8a03151f7ac22a3105506c21c31cc60782252001ed7e05b79e168158c70294b606c178b20211080147048600b2c7d0c0a38402738a3c41345a03249b7e40c77301e2881c81b87903b876e000a71501c285530161b001a000 ++ decodeFix 12 40 2353997 0x5f885803209756cb00c490001483a0c1147c0151fb8281ce2901905d1683d5d30aa3fc17cb605d0a72f7bf0098650196d50101a9780484ce2941ff2100d8dcb98274690420a807008bc201f20a6a829c5d04511d2184903c0240392181760a0103c6598556090b50a54d802dfa00107202c28d6709c11174c1d44c03724600437de70ada862040e11c0187ec0b855f1a0271295704bb4b0a464e02417027029ce40240e6fa0160a55a41d54f05772c168069fb0181ef5881e44106c1bc8a84a46f0a9aa402c04d9b00c6c621816ea405143b13009de701827fb3c2251e03914ab740444c0011118ac2368c06200fae802c0900123a2c40f0540361d7d604c88004018318c1ed1e0043002186b80917b1206342100a02e000 ++ decodeFix 12 40 2390438 0xec2aa9d02531eb9807f0e0120631302114c02420a2005648705942f1a83c2090cf054658348ab00022b1c81393503b2970241a8d70352011600ec0a01109c21812dec001be5e5c101e702202113014d670131839980b430020372c4811c4c00a07535c184d903e5a300c2ab4003a33335c13086006591dfc55cef0ba68d8d80af79001021e002c05d09d8910240e63000c3c9b981696a04514d0680c54d0244f8c381911e03b79b5f8294a90871fe0241f5cf03d2944f01822a0400a85f80cb8701db041942c3d90a0ea03180f48603097bae05478003e0540fc46c0b0642fd3500b6650000de0042622a018054bec4544d0d785269813d1c02f4050140a4d70094e60043ae0a094207b942204e04539c0041d6fc068000 ++ decodeFix 12 40 2429171 0x4543360a00d13b6580b86a01b0de21c0f1380096ae7082048701e7982d802dc30011cb75005c4600a1d40244e1e70073061a82405d010348ae00cb4a00023409c0fe8201f37570c1b03402c5ac024172e500c507478180630521ad09c14e6803682b10023566060120160237ba02f9c94783f04007c204c3408d67019261e5015c01045222e602bc6607f138b740f48901f729164070010164dd4700603400715f3601311c0064e61783105201130cae02b86300b5553c00885d01d37b52012c400017b08a40d02000b37240c158d70031e905c4d6270ca20d17c9ac8719e15cbe82d04d0044717081f45f05061210409daa007138798068500051e66f0140410100baae01dd1c0271d10b412da000b0ae53031817099000 ++ decodeFix 12 40 2464226 0x6141499f00059adfc21dc20370a5a9826c0a0410e47f8111c203196fb2c068ef00a8881301a27e01a06c65c268270256ed74c190f103b58b74c161c303a1e61501759604f2a615015f7f038438764229240553f32281e5d30333f3bec0c86b02d495028264d70533e43bc324480a9d6833c073b700c0bd5a009c2a0253db8a4470340dc4a43201188a0132a01e01b077039c1e028145f90444148d40aca9021ed967c1036b01f1086843482906d0cc18c0436b00f3968c40a13600a2529682cbd9080165c9024cd704306fb3c308ab0404e6f641d45305a35a9900f4d701f3b49441017f0220a879c2087c04260c24014aab01d486da80a96602527366c1f0ca0363546003e42e0862945480e4520030456a839c630c5000 ++ decodeFix 12 40 2505476 0x20013efa00d37b8e00ae330010de1f89b33400c2a9c900dd8501a2761f4042be00f63320837afc09422e4d41cfbd0692346340f2ff03928e4082f80a0142340042c48604e39c2ac0876801e16b5380aba50250b77ac2a4860764f2cd419245031ba67340a45401c01b0041f6db0622f41481c86e0408ac8a813c6b0301958242586b0291c53bc2145205a8371f00cd0300c03f0041c19e0020636182d05b03e4209d03900104146816c0537f00edb99683bc590c0222318122510252bb6b02ce92009783998400c703f6f61040628300a45022836b7f0b51085303606400716e0240f55a00214a0a0096c70080a28c01fc8d0521aabc40602801531e05c3368a0504e68a839ccc01a0695481b853041f2d8ac0c12301d000 ++ decodeFix 12 40 2544167 0x4dc239350840391501bdc40101ce8d8069d300a018220229d30080547ec0e25901a4595f80fa9303468d7f80740b01052e0100dcc600805d00c1f8da04b64b74c223b40380060082362207f381568073a500c43502419c030651cec9420a29050a776581103c01b0e4d642ba4504b222940072a70033395301aa2a0359541e011504007006100275c30903ab2003040203ea830e40a83f00868d8a402c8f001465b980f4d70302d38d81106501e0d21a80f16c0393f6218405e90342341742119703b03c1a4306290b42b54940757f0105070e426ea703b06959c1426403248994410c0900c204c90218770632cab3c1acf201b80d3240b74000f2131bc26c5d04e4626c4298b508c2f75f8ac1800624f522012452036000 ++ decodeFix 12 37 2579774 0xdfc350870bb1ce138170590292f78a4381e905f0c665809d750070249bc15e290482a61600b62c01f0b465013c0b03d5be14c32ae80b51985f8129d50370e718c7db2400632d754095660070933f40d8d80030c318c0f78001018f0a016dd500e423e2c0a27901a4b37100a62901c36c7fc2999b0397cbcb0143b301d7cb5480ac700047fb5f819c860380990bc151960345b8e480c5960142343203ed1c04e6931a439c2001a2c77ec2645f0661a40d048dc20490ffdfc23c4d08d8731f40ee2a01106f6b01547702a1b3708065f40135ee470438090d12d614c3d96605c1bc96c2317f04663cd640e40a016b7cd6438dd30390637100c93b00f2221340de51025000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix008 : List Nat := decodeFix 12 17 2611640 0x9200dabf00c4ef63c0b4d802007b6681444c02e5197e80f6cf01f3120702e80a0782e838c16a30047129ccc210770740d5e000c0a100f069d5c2cd7409907b1f41b66204014411803cb50029450240a60901c033538140ca00f0751c83f01c00315016c026090034625980ee4603111d7841836a04f000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix009 : List Nat := decodeFix 13 40 2621474 0x543e3ba0f50511940c01581902b8860381a8014e107a0238f804e32174c02ed00013289de09a3700917ae9501b118010a7a3205fce001e150ae02c03a080514c540eccb00e0c33aa1160fc24d45243822ba604e1260e81401001d1477041aa4504442f24d0b8290194090b307c0a80b431221c282bd01d0453f20d56801a8bf441041b300b8a032703f89c01a1d40202bce7062109a980fc0080a0b4c0a0ca5f8120516f601cb840320450b855e090ca15a8f811714800983d1c02712001c270a680c2fc00a537c0c1a6970190c4f740ef7d82280925d057e600945ee290518c804629d23c11cdd01a535aa60c68100b2dce6502221c03c042400660de0665589dc14c960066a387207a4300789a9f919a00c5603902602281000e000 ++ decodeFix 13 40 2663270 0x4102300100c328d2a0300500285eaa7032a5400040e0208590c016228060278860610a50040d2358319fed15042e040f48282602010c07e5fa0e432a2a035e105de08e4481aa59a740621780fc5e8348713cc09e450194176e501f05d2fe08ad800d0445c41b48b032c300618058840021e34782542a0150dc8ba048d580dbb656a0908a80881269b850d2c1280391302ca3207f08eee60b8a78062b8283096540230288c7051fd00665fd0205145a0ba1f82861709a82d0d214c04521c09c9784003bf060aac9ce1c0a23701a5e09000825b005a79d970658c011c2a0e10229220341861901c11b0421a115408e568128a204c027aa0061ae2e983f2720433d12181480101f0f790e1bcbf835873a440990fc0e468a4c04569404e000 ++ decodeFix 13 40 2717933 0x338095e90051abfc606c8100c81691d04116000409c1380ca040264d7218188520507e310e0d0bf02a8f873406ef340ec17acb80f9e402405da103300a0861cfafc07a2400e82c447046b480e47b6f30568b00804ce534216430170de05c05029805063d0404311c0241980482369407828b4201808a04d1110e40d40481b8798c60600e417c5529a864e4804c5f11bc0de6301a2c5b540d80501992b48820adfc7604986306d0080308eb7501a45205c16809c1c6a601b0ad40905a1600947fef30534b41460e431810fb40392404861325001b0056640151e00153086d03ba980142d60141b5560321950d61543482a84bc0a1693180a4631ed00b10000708f0041b57e00002116a0ae2801a992d9702c8dc030b7dae815f16002000 ++ decodeFix 13 40 2758754 0x81e0690451651960c10501008105f03d82803c38a0082e44403801509c19c6e06515c26c170bf0528948f004d308100d0804837acc06007ea5009cd40157385fe1304b0242e5c5d07c21800c69d0e050a9a13c10b6a83280a02a4ad3d21e01c8479b93810b20041010208181fe1a02024c1c01090e00f169b2e0160480082a08705e6e0050ea0e1855b5400221f378069e6005304a040a804825851c77098b9c160c54238795ca15e1c803c1496c01d37e0dc1de8f0511e570e06979c0d8c243e0120a801d25a3c41b1aa0331983a61cce1823159dac08fa8c0fc4c9418781fa16498483803e4b0020d6dca08c0900e0e06ec0b821c0dcd3e2404e2d80183d22184104c0ae160a9a0a02901113d40a0bc55c2d80ea0101d20a00e000 ++ decodeFix 12 40 2808881 0x11811a2d0391740a010d540366dbdcc1807202f6090044cc120cc1e018c2cd3c0390ea4dc3851c04b20179c1b46a01f186bec09cad02501eba013c8103051f17816ca5031798408438730047ecb3c3106e04b0ba9940a4ec00917d3bc1142a0254b05fc09c4701806fe5419add05c7d77e43f4010c235a004195850474ce8a42759e05020121c1b1c9039c241801262a03619b11028a2b05d42fc34285360510549941d0d201ec1ebec1640901306f0280bc5d01d1dda6401a750034145540e79d03618fcdc1ff7f020195c900e51c0166576b4234440721832a42105807b021178489c210f297ebc12eaf03beb25a80987200c03f21c1f57e0224bc21807e850123e7f141ed96021ee8004685ef1015281743047c08b000 ++ decodeFix 13 40 2850347 0x76811deb01a4b00021746805c11aed9036e0008c9c11d054ba612ca621682c68f02e0b7760038290018092e509682c164534440358140c22d60a03997d04c2220021524002b081d7f09253c1815f64001709e008528e201138900109483a0c4a7817947c7c06eb98038f314200888201c31b1c84947c05811d59e145dd03800a80910ac980d4228bf03281208e7478a40b09a0060b8eb236b14812867886050024074e3b9501b75001811d6d811c5a03a36db2c0b9ec806082bc002b2000445cac485035411a19e2380683d01834990e16d4b021824e850b03e003cfba4f81b49203808a2181462904414a706143b6822444d8102802c02805404857da212003c1cc2025304013c8e60f9c0031836d360627bc0084c23302355c00c000 ++ decodeFix 13 40 2891282 0x5500acc70144443b6169d982202bb7f0490e80cc36601066c600c000c8a82f4010702dc64c0def80282cde3306e6a80ec5588184f4ec128222f64230880094ad388088b00089e0c6f0985c00940676f8260120926b4008264090330d089810a0281c0061c50e510c068390cc83d30a0345ca2182b42d01f1b33ce0713c00d02100a0c85341de24acb005f5600231e94c44c520f92d1d060a01a8090ab05d05d0f004149b32821b5802c5bb70c23c9700f202c8e06c2e80b04a4c608a99402060c3e02001201a531d280b1ab02304cce80f00183a857de70890fc1f1188e28461140b234b9944c9c30600fc02a065320111ad1e8010a6c03d1527500c8b40180f3a106802e0bf0de4520fa4a00786032404d53400814426882a9c10a000 ++ decodeFix 11 9 2935259 0x5440607880928b59836c690ae067f402420400f4d3380472440a0ab74c140ea0192730d0044c60046600501770c057909a602c60004d986b20b838016000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix010 : List Nat := decodeFix 13 40 2946914 0x65c2d13908b004bda0644380fb2de700ee18c104e83530178f001a0c08a80fc8600d5598d2022cb00708ad1c018218015ae8aa02a81209063367424d3504c18c61a0781480c99e0c60391a40b0e460105023a0c0b1c64028a290904ccb8804c2e80652e0c6053824019b2481025eb201ca80e0022cd801ebbfc520b45d00d01f80202f834074210008610e60e01081751bc882ef2358f80680780096087c016be804d07a6c0238e608a11153c104fe03e15a80205f0e00ea100582508a4088492f30162dc01871a6a82d03005e23ee9411af3837a4b54c0490a80a558429017208008708d281780105b09935a132bf029831ad101154800471a2c066f0013e066220061c200502135a1240102fa4602d0804e4134b7dba053ba80f4000 ++ decodeFix 14 40 3011927 0x5a41885805002281e04753801436c21c428010f504e08807700415468459841f7f017279d9614619403051c00840c7200336607d029d300583ff8a82342104017acd905b1380901e3658269020180dd540051aec010309b3c2c85c07d17b94c0ea7101281b3b9408c5d00c0a470d0971342142be21c1c1eb01d5ae60b0537680e49487342980903304ec0205fa5c04841dd640d9960190e343a0774081d42853c41847001403322a03b15004437edcc1e48601c205ad013e17c1842b518c0f72502203c21b0c22501f41c5f20233250090bd3402968a44182940e80f0d403604d404078e00168d4407c3206e09532100101a1dc060c785a821c64045234d4709c59810c2402a01a42a02991085307be6416d53f99019e810380d5c0a143ccc3cc000 ++ decodeFix 13 40 3078125 0x5f8165eb00c5761b0253e50832ba44604a0100d48899201570200e0cfd3c0e49200c2c12040562c000c29288071a580b8de0b302707605c636e0420e2b07625687e04e4b012aaa8490320d00001ec2f02d2da08e42f8c02980a0061e301e29cbf07d8811031fec34438d68370622d00224a7e201570001a07529a05e1f80825c92f018a0005458ebc06604e03222570c05487008118822089b500f0031e704b8b41068a400834ccc052177be8341f9012484c520477b80c9ad124039374030b521d822e6a00a3a24741caa302261218e0a08a81105ac5a03e6a80ac8f43e8218ba012090f900180a00309da7801fd280681bc69091e940054048e849acc0cc66608c0c66e00b118b8e1a11800ec26212062b7c03527e230022a4002000 ++ decodeFix 13 40 3138089 0x6ec1678003927de1a13a0081020e80b0ea0481209d815042f4a06e00f8a40640f00c01505a0a87b01589b6fb04fb9c0746ae3f0b235a0c88d6e280d9c30235400160c62e80e07680b0f1d30138f311603db8805c02a0241654c04674ea04091b1012877687071ccc0ba4cce107652e14c7cb1dc080360122d33ce074e501281205d05ab8015cf962c08e3881c6b288705d8091097fb0141971d83a2a0ef3047364055188b301c01403417a5a0134150326cdb8a0b6ea02746f84d0491300da2fe3b82910403ec5a0b41dc5800810fb0a06cf30049d11c20e621c11809d538388a80dc01b21c1145d00713801420a2e842a6d02d04865805ca3eef8348020385d60041ae290210fc2980a82c01f2245bb00de08000eee050358120c2000 ++ decodeFix 13 40 3207905 0x86c2c42e02406c6821369b0488889d50ec8a414c2221c00d09a030315b942d1d306e0a6f7a0bae10069314580997280193d53b02f3a60968341e00c6820043f18ba08e3780283577f0ab13c04643c3904e52810c4aa09c1906b0310540d605d948008889c312c2281181dad18951fc0905078a420e2a0761c0d2a0902381a839c5812911828c95a1709d2380b007e21813d8800f4d5b3a0bd3300a07083f043024024ca2008450f80ae2850ec2048704ba174ca273c00761224090da3cc1608c42f016a6c0417281a45ffda12d0ff6e616af302c01a5c40a1be8138fa83e82dada088fff4280a28701a85f8ba19200824a7da5a0316dc02c6cdc00463b20180841602d802036457896041c0000393f080c46ac085ad00504085a0fc000 ++ decodeFix 13 32 3273467 0x3600fa2a03414e84e404f30915ecba40483d006863cbf81812001e41a1183963c08a08ea2a1a3c002701394c0368a808c7027e84ae9c1159711bc110d800431ff000ae4a0240d6a0903d4100c07c82f866e1c1400398a430e2d036610814314ea03408887c1028702c01d4af813cce0309ed18c5440b07b4ded7409a1780690802d0c04141c8816f38a75701c2369f2c1b40b050073802137070288eb80103621800c31ea802fe1c0801535980443f00eb95afc28a1700d09c0040a5dcc1d431e8207cc5208c1b95f829e3a0250a08b02960187f253b630c99900a43f172824a3c00c000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix011 : List Nat := decodeFix 15 40 3324869 0x4740e56600c8f640080f38a02848562d03d3c00c0007afe1c99a02880cf1542d7da02a0cb427017afc01e2208010e574c114172c363e22e89891495e858a8413d25e0cc0313840603aca29098320094a591000db9981e9d430041913503b10f37085935c0c441d3d90cf5981344f80621be6c04f83ae13c1614c00515062e0be3562861dd05804cd30030055a040e41383016ce218396fa0aa32ac9b03800209e024d96114c3c32cfa25f4096c100203ed164200d804002d04502fc5205a1bd86f0456b00e814a4542aa4380402d99d41ec3101b0990330688bc05c2b391a0dcaec2704b791007f7400689996ec2d8880090e521d03b87e0542a845f1516ac3b837390205178812979100426c2f0310f0c170948e405200a801024218038fc00501e2e105d8000 ++ decodeFix 13 40 3450302 0x8234470723690a416eea03bad0d6713970c3b1da683056d2a07e28b5fc3ec7203b4774520c613814878e080a214808abd42e822afc034267be81245802c3ac8ee18acb02c40a5e603400c084a68a601723e049e3f0d04294c02a6ae05a24a648129ea996060d1c109eafad0409b203ce7074c0f86e0212e510e1473b82b2521e6029e0007283f0d8500500c0af514c0677f0090d6e480ca1182b812d050d30d40b0c8a4000bafc02b620c3419e2d0359ed61a0640500e9503e503d6580c08345c12296e30e0e770c04c4000620d26e1694901db7be290870040e16b6bc021de604c3ff4701c83406d1bc0ac19a23026db8dad191f08284f18ea01a08e0172f31902dd4d0553798d20267600379b37f0d3c382f0102448353a606a000 ++ decodeFix 14 40 3556562 0x2181bb1901e04993501c1a402469c1301e54c0662786a40451b00602046583df0d0a7aa057e0ae00c26c96018c06e2900e1d722a0d42042adde21042f0860893de1961f61f458c52e1bc1d0f20410b946f06f9dc0427c33703870d09b1cd43c04221803d0ef9903f8280714914860b22182002733682100205117c597090dcc0b4a567500d7a001a336c750936041b01cb52c134fd04018553406c21804c1f540c1d43b06810205d05516c02078c7e81e06a0070b70860f53b80a07f87500dd3402a5dcc4607979c1185f12240956600735b86f09dbd823492131c2b0c6039b6a2291735a40cee5cd0458c5e0895cddd4140c4000057c1303f7b208d02717f0a036c27c3bd09c0e6f201904f96703b14c0b85ee1184722a0e91735aa125178014000 ++ decodeFix 14 21 3678278 0x3507f59c035e4874c0ca0501f0d151408c028064f0caa01d90201c4398860811dc12c2d699010d7e00c3e673503adfc0201fe7083400a03d73804e0425fc0090f2a44197740580888630cdccc20802d1c8132b90463d77330678ac0d47057ec22df50345966290522180817ac4d8789350cf91175917917c5248af7082c8ff060136b240980041201d40b4294d80650b120609700c028000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix012 : List Nat := decodeFix 15 40 3746027 0x7583dcf202a39f09b82514c02e1e78df0bfd0410026d0ba0909b80a8f96530235310602c228801b2520383715e606721c0e0cebe0814c4a00302d3c641c22e052013eaf82a2740280f7a2e04636804c63f4c80fc4383d8ff9be844b8107d17820b84cb5601821005903394400ca6576a1682a04f51f3a14228060350703330473541084a1c6622ae002a09993a84dfc0047a2dd72c0d8a301c12b44400754200845f11d02b12405135f3a8158bf0330a77a101403e0422838bf8306e807e19447704970c02590fe4e0a5b60103e018248240410317b3b509d10e2104cc8520afc341fc4595f406e4d81294196b03d22e0411f03b981787601a8bf8400b8f5c0e935c4ac04bb5803934abd007d1c01203543908511201422a4c71ee028244459002027148030000 ++ decodeFix 14 40 3941066 0xdfc23c2e04dadb87318502851d1461e4440780ef6fe51d026174065b120ec12d040011113730616600454859441880202029735204d47c0bcb376ec1935904b864c0208567019c3dbae448e1b083ad944e07a658068bd0dfc3d40103a2c88c80cd9c003c06ff38338870c1012c730f5e001a98db70c2b09409315fc270227180421815343e54c0e69dd5980e8fac32853a3681885402f613b811151a8355386cd02ff5a08d090f7f07e4c8191e5abe83a7420530b888706b7080fa9346a811017031187a1b103660026214178166c001c057dd322fa044fe4427080603b007541b4b03d6c803c9900082437f0723e2b4105a82c1141112541d001041408c5e0aa598228f2de044fb4005137bf8d02586c01e23ec901c82b07000a87c05a754160000 ++ decodeFix 14 21 4123586 0x166060174000126188394880183e706314801012046831815dc202a7b609d4c8e00dd4a1d19032d4d03e25a5e80a0150080f1579c5322a00c2905c40c500821ec221241ff7303017f42f0261dc0312e700c1888602f2a55110365c8070d6ed901c74002e9c9c581850284e03db17410c540094e18040741c81047775f84e80101aa7343a0515c80c69d679c1242904369545307800c114000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix013 : List Nat := decodeFix 16 40 4225688 0xd6814a140321164e00608010ef0c9f1980bb4a00b080a2181ce090190b525fc2d05803e09999d024166072441f5341ad3405e2bb09d04139a06e2fd602c4cf7410625f81a8218470790e492b40966201a07a1d0006c7d00b508b5782a00a00a32a602c1fd4c0200c39dfc2305904926ee1ac1505e021118e1740e40a01328a41d440c5d049028275423a1b01b17f71c01dc58008239a1f80f77f03207b60f4255800158cc470831fbb07824d221814a290201890358081c301f0060dfc4888606d0f81ae01e6d001c0ec77080b44d00d19958ec24c1400609e1414397730c80e2b0042a4630561b63028040ce00f03b17082640a0534f082d423275013253e16c4c6fa00110621b806566006020ace80c48901e159c2182b9aa00e0b224845b13602c0cf3bf00b4010200000 ++ decodeFix 16 33 4506521 0xb404d9d300937b91cc25c6a03518878541a458056014a21816d7e04416650080c88000017b21bc2a9e601700d51982ac4d054783f0ac062700154de25dc1822902d2412ce41206e00a04c27081bdd403d156674c35c690b720137e83b35209c2e051a40a07400a0360b1c2e8f001780bbf4c1242d01309ae3c82edfb0111e2a3501cdd30061dc72202897f09d1e9f5fc1ba5101e05b87a03929409e0678d28204d906e1cb97143f45c00229347983b40408d0396754194630180e611340ae29014000c3184ec701041bd8218190880311af40b40d001001013b990461d700a1fd731838c8905c37b0134073240190ba602c286090940000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix014 : List Nat := decodeFix 16 40 4778552 0x40a86e0081776ae01f5630127881da824e0a0890f570ec1fc2e04d14431bc3132e08b156074c290010442886c940584d00915bd36029c2101a4d880b4214aa0471e6c82412987048090694c1001403209068a4295aa00520bb164859aa0fc321f754334210b2077a35025d9602a38df0b40d8310034eba0080b83a0045aea8a4798700d910a1028114520073750d1045c70085096f1600337300907ef02883d8f17037f21f03e17f0855985e942d2cd064a2ffa581545a0156e763182822a09f49f2948320d80280c1e00844b2f0404ffb2184ef1a04b615c8a40f80203408227a4273c3049205814c327740a31c861606d002101b9794d41fdca032380760052c230fe10c29980a5d701c223520016894025015f40c2182f01343890180eb340251e2abe8175aa00d0000 ++ decodeFix 15 8 5275685 0x74c0e59a00c5340d58660d6118c660720b99d0270580a061caf4013cd763602080303d7417bf82db5401637740b05d8a8041093e9a1b72880f0000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix015 : List Nat := decodeFix 17 36 5396687 0x8245fc3b0721fda26e13a1680ea4e07810b95c024c0913bf90a81407001352202478100424df814091c0815020c430184d2c0901ddc3308e35812c82ade042e8650050e0bbd040c3e0a9a06c46e0d821c09d47c1bf81b82a04a36360080f78001d03ff1b81946c02b9eae04706ab401282dbbad0958041681de200485b7312c0073dcc0fe0180904e9c2f14110022c3163bf8580ee06420bbb3c3fb250910349c4630ef3013876cb8c07d3840caab34098452fc06e191a0a468b8405d4db9d0a2c2790158e2506e40e1b8fc4d596e509d0d41ca0750c142146f0589eb38282b31484c945bc0b44200443d5ca20502cf0002606d57082d75f08a324640004a7f802966bde60531840cc3f491602b0b20460000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix016 : List Nat := decodeFix 16 40 6070958 0x1dc611aa02407dd3c43c97e0ed0fea7981dc780751f4402c3e0470c50222004400530cd2b6bdfc2f9c206e91b0cfc56c8908e51c304c3e07d03a239a1dc0b6960205277e0038537041b0821203707c02365a30d448863110109202c197d804750a0f149a9c21872d5df6c2bb9a04b08676689a06b13507051501d07c0410c398ec4b71c10f03514cc0d9fa00302583c428e7609c0dcbdcc2fc0600258415a41ce290190cea104352a90216843ebc162c504785ad8549525401e5838cd02507307422c817c27a29021187e5285b37c0f608884101cd360191b548446f1d409cf24f410203be0120366a9c0e9ee02504e6e34389d10bd06278a81ed4c0715cb813406f5900bb6bb1a85978003805f11b81adf601e17d9cb4480420c00f548a4a438105d118e65c3a8480080000 ++ decodeFix 16 12 6608621 0x1f42b4590527c710043d84803c870c02c84dab0d323fa7082847508b0b940041bacf0212ca07542446a011a7193e01f5b300f93d8a4810286022614ae0069c010ba773df201f86300e14a014c9c5d32040a3807c2108007b0000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix017 : List Nat := decodeFix 16 40 6849104 0x41b5c301f38d97ec1a46e0632c3a10423ab80015160c3c06c6300e103b14c09dc40258511b94738010540f1502c1f73302d352b74c1f863054336cda862dc213138c75f81577f01829dca0c354630a72d2d0286ef3e16b08f79101aa8b01704ce8a4748871a031b621c61c0214582f5ccc279c304410c802c43b810318d6f65c35c020177905f200900100b5604a0c1f8f703ba0928ac1e79e01c63428a4253650441332ee84e5aa0e91b21dcc69c6718abb1d1b8079d30011c0e3c024c0105331357105d5e60b7765fae41712901c6b3a0501461b011815d2943365007f3900d68c81fa10d0e34dac4f7d1020107a4d811c58045191d7505921c07148c3af01e2c30670903dfc5b0770e93eeb6a01c2290306e5e0280d54e01774bb19454de81067deb1f40fcec0000000 ++ decodeFix 15 12 7555784 0x8a4441ad09d9ae64388a3ce056f378800ec21c04cf01a7415afc8490f1bda82d31e064b9dcc184b3a6012bc7c790322000016c08d21d22000e5b3ea044102e0cbc32a4388871e0fe8f71800f25fc1349240e20c0200168000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix018 : List Nat := decodeFix 17 40 7728290 0x6046d1d316b24a0ace1800084004a97cf026794018bafcb40622cc0481a464743244d0090ee38ee28005020019ef900844480c402409d0723f809cff99f643fd1e0af72e2b0e03841004a679f9c1b20b80fc9ab6fd8320140623786b3c098d801c13d170435c2407d9b18c1302565801430a8cb0dbb2c15428472a888f340893958a9a0ab98825017a0f10b5b4c25c1452828820141a277858a8382e50af1dcbd120bc43820883d3b50241c80440318010458a60e80a9579810a1b0102836d0a0d3a001604fec4d08f1901c0543023857eb411e695100424fce08327065060f24400e07ae9e81712584387fe04a8d8a9a04804e6200570a201cabcf6fe05c2080584cd78004f21c0741b13e30962cc026c01ee9017a1f0510241efe1eaab0338616b6f07ff640bc52ecb302d2d008a0000 ++ decodeFix 17 19 8464934 0xee13e1b0301887c5e09e1bc1841770558458f80e804b619854ea304300b2fa80344380b8a074720de734078578ae183e8e00e04116190923d921a10ec05e051a500d02aa85b2507987c012134900b7020184ac1dfc355800851105e8c0398980306ba07209ce04170cb64320570e40f6077785812ab50258cadc8a1d96c04c98295d7097a9c0202ca0eb83aea004a0000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix019 : List Nat := decodeFix 17 40 8746319 0xdfc2b5bb07040ab9143083783d987b3ad09b24400545808505a006002fb858a81408202f5c1f69a22a1d835012c080077c9812002162e039bfe01825414d831c6a087540c37a0b4f380c1362d030a37ec2705cf4438472fe0362163a0c2200204523314e8220df080285cc5f17b0742100a80218c26d603668401341ed9604e06c4c1207be10091fa1c7c1c41bc4ec525c24814c540464d16dfc9921b06120e800603c2380a2e8d87c0e6ae434c5341d18319ea01900da6a852c0a0a11f1889203fb580002ca2bb07f0a80c81e850203532c0954ec56a81d04705438adc5432a400a4000aafb062b84048bfefac880816023c9dd62c1ff0703d1714f68127ea03302b45ba0577100a01531ec852b840d01b2144c4b9c20a4116ea780c05482003b734507f8b01c06a4af2851bb40c60000 ++ decodeFix 16 7 9687884 0x6a889c4a145a1a916c17ad400129a3f5091d7c1e813a779870c6e0dc33e16602ab82077c3066a8b340a0522b5ce00ef40a3900000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix020 : List Nat := decodeFix 16 40 9853583 0x2440d94d00950d394c33d7b0bd01561e01237f01a159cf441dc8804513f5b08144470042bcb8b01e369007135f9902f089026009900849f7f04a9d239743276101c208589421dfd03aa0a78082cc0a0acab2a1383d1c20ab3f9fcc015c7304707898a805153001283502823c4203d32464245ab74157235b7202997c099184e31c2385b024120cc344919706126e8b102102200b8037d2825e2f0652235d005d3810b10b0a2200b06300668df5cc1406a02f11c400c1b6e500f7f2fae02127401115a24982a5ab0760b97c1c1c1c202010c504c24c1103927243c820fb0029188a40c546530840fcf334157cc01a2e50da811d4d0085be07481a9c5015585059c3a87308824ff5d48725d0a316ad60c41c540f842cfe187d8811e64db2cd442c0604bb3521202a4870230000 ++ decodeFix 15 7 10418381 0x1940b19140d3e9daba05e53415038b96408fa580c26c721c3180a06c1bb48185a3ae1165a3ee605a5a0114ccac68088408170000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix021 : List Nat := decodeFix 16 29 10529822 0x6606e197078b0e58241bb80031095a0085316803308e819411880013779d4dc75402088056a7146c04917d45ab71837ab808e4bed87417736010584d00838d2801c095a11c56eb80416b2e82c0f34a013b0137cc1f53003d571e5041aad00550d0bc9038c7c08613b04d8418730c65fb2dec278e204b195979c0fdf900d795631c09c67025e3250283c5f904eb0340283d327041542714d69ee805a273f7dc2b1360860b734f48004016d004820c7c80a14041761f479c7f018332a1e02371607f88bf8706f9d31611c771581961b0277efc7085d4890b70000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix022 : List Nat := decodeFix 18 28 11170178 0x200fbe3b0e2012e40a0cc11c264bf2bea850ab907f3aeb62a079a500704a1322467c7812d179880a08ab8c020f813e0024e2a066a5b5841111d6417800b7f102aa950770f084700a4d2c1ed13b2100330020993cd8f440e249c2fd18d44745762a01d12ac9380a5dfc0dc2a481a821d04007431d3c219ab9409c300014c555370d500b7dc4056f6414c2a5a798411fa0645d00d390c78982145c2ed28681050b02043d1e09bed80383caba540e0400252f5c88719210c1b7c23a1682546a0371f9f9ad1007c82c896d2258355e8088028b37f1a88b45140000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix023 : List Nat := decodeFix 18 29 12526355 0x810a24dc04000962004d5bb028c4398870728a8100c87300c5b87706e01be72511d204208a9261848dd031550beb0470c78b00e0457847c99d3612747cc4c816b1782794b3e0307b1e70ac0f7bf6a07fd64134ddfac60dd6b327a1cc81fc0f82200e8a9505342e8030050a21bbd20d65c5896b0cd8c1f69502d3f4087e09522c0dc0a0e1f0c37e92a04aec80a06a7980d7b9d302c2e4420134f6e0380ccf5000c8bc58ac4a9e01150c99e9521621c80c1d1600c6fa2a0c1757f88103386c0306d2fdfcab5e6162079448013302c264331baa80805401203d17a21867083e40000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix024 : List Nat := decodeFix 19 15 14226221 0x2f03ca3a07206df938044124044e2fe32e2832e005960d1be02806400d7fdf43189a8bc19493835e608b1f01ad50e7688038018031d2ec2048a56912920ed5650458dc01c0df8e941088a821c7bee92a21cf381892042ef81e567033278dd3883705003610d104b0f4ae407af1727a813c9082880000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix025 : List Nat := decodeFix 18 24 16022792 0xba423c7203dca1044d099b7824ef3c7870574020ef3bcb8ab0c85341de366a1c87c197130c7ca5e6073f641a7110710420a2a0303b8ed671abe4c210e5f51d01c1d3050362c50323321c29811109a42d8870662868c6d0c0cd40c8d5d541c5e40c0ac098dee515fddc0c09771b1828f24003056e9fb3d48a8eacfc542b866c021244a0ac03098dcc0a04c5fe0424f950660d54807061c940d122b200c3db8001c5638a530f102c392ae1c1785504e0de1c1c62a0ad0d827c0000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix026 : List Nat := decodeFix 19 17 18075368 0x900d0a302b884125744f47207d35659ac837f8407a309a82a0881b81dc56130c61c04400f8245a1781576a045339c6299f65ca606f8e225d08c34c199401350222801088b82bce946461d13413bfc1715310e118561c0480e68a81995c9c45840c9b8d6769da1f032f6a051149fa55067c560042a2282201a604061f6e96e6184fd01680000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix027 : List Nat := decodeFix 20 17 20318777 0xd4395820180fa35f7436d970310a25d688180590520932a2106561c01560abfe003f04e0e909b133ac689e30dd0a2428904611a0e545c33c743708a03c0e157da8808e00bf14fe216c4dc0c06a4b75903016fcf0510e73cdd44854b0eb1134c4dc2ef8001b150f0efc24610051289d16ec377010a08d5c7bec4134b06e0d71cb3c6ed6a02100000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix028 : List Nat := decodeFix 19 18 23293916 0x3250f20c01b4d43b9b2297a3877188c4030c47911d12f10cf2044ace06c1456b830c48241ecbd5eeb60659f00ee96e479d0887402f3a3c234816558038b1d140234a7507d43310d340a3150271d7605c85b96b01b1c8606d947430049f1997812bf8240fc7c1d5f62903906ba52901f40d77301806109c014c38a170bfafdfb03387c01801ab8d44a00182800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix029 : List Nat := decodeFix 20 15 26236103 0x43c1a99e0170ab4be01633593fc05b4ae944107c03e0f5078a85629c13a5e5e1e78213a501108ab49d46106d064815a686c98f7a16618f1802c426e60230a4948a89654d11966ed65a43ef2504e3822f7945a85e0b75202cb94529680c705fa0d346e03b0054d325d4c3d11e0040c2a61b87f0661c900000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix030 : List Nat := decodeFix 20 15 29205017 0xd649e0631283c8a01b862b5903a1d52320c2330a00616b84c3479ace19615b0a75036f1c01e2e9748300d07200190909dd05347106d35cf70d40d3630313a65fc7c697800e72e305bf09447b13bbf943dcc5a04e067640ecf6659c0260844cd6be83bd0406d09eac8a85746f0101a313ae04478007e00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix031 : List Nat := decodeFix 20 17 32952488 0x3b436f7504e99f87a00ce22b24801fd72208d85f1039685b660243b807235700d302bcdb02216f4a824ae38103800ba6545f422b262036eda18171970166999c170731e108c18336e004c4320112b2ed9b0983711cd90e3109065a8505c040e67744076003196ca52042f4c900f1654b60027b3d00b0151500c7087303d63f0ca1417c0405200000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix032 : List Nat := decodeFix 20 14 37355636 0x6b04a8f100812621138defe01a10e83e8ac68ddd1839779da045a1d60fa48dfe40030a7d0620f9b12207ce090e60736bed83821b02d1ab1102c2d87d07c38412dd88c50504e41736dcc7307209c3e80b72c6880b1427fc0e0113d6a713748c6f7009db2407981123bf490bda0dd00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix033 : List Nat := decodeFix 1 1 41929946 0x15d1ad4c048a

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix034 : List Nat := decodeFix 20 17 42681719 0x8fc566400cc35fa386c535af00d5abdc1082f6fb06f174ab16827a7504bc58e95a1e02e95003d8788bca7caa260759e1d44231ab0092a6b7740900720400a218ccc9c3d90af5406c0f0776a315f0e27dd643e47c0290986720874b6b10d538cb4108ec801bb1ddd246861bd517914ec87e82327504655fb02dc19af500c387fc0c470f7317900000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix035 : List Nat := decodeFix 21 16 47372804 0x7ec6a367195009cd89e672a715cb937447031ad2051c83bf96e02be4e09067b1e760ac8810b20acdd2a20ae768051068cc663cc1e82653ca163b8d69b40a4442d1b444d9040096c754c321abb8023805bec88299f3c218696916a90b52c3f22d675dcc66afc00a0adb552a1fa820084fa26ba51c81f82e01e45d5381791200400000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix036 : List Nat := decodeFix 22 12 53448722 0xa8948ea1ed01ed208c0b2bf82003d920f645087610005d4be170be6100f831b185852ac0c121056029910a31681724e6cdad02573b0283a4fc47e0beccc29017b238703df9f05715381c512039c8225113cf5808806b1a004d29b4a0b768401c00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix037 : List Nat := decodeFix 21 12 61137260 0x6a50cda53e68a1e1b7629bcd84f88417709106f682b06c4ed68127302489a95446203aefa02e1e334da02413d85f86441e750f4e3817a46792d60c03041fe7b3871a0885f1194125917023f8c083b11ecd54e187ad8415b7cec404081567ba00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix038 : List Nat := decodeFix 22 12 69650723 0xec4178c904b1f11614e16bd704511df4b190657e7017020e5fbb316414524415d1a04414060b526076f641297104188e71322007e8501222c953852bdd6457e27c52cf0523c606501b025700eb0f408427a2feb1e60030d820259d5e17387056400000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix039 : List Nat := decodeFix 22 12 78133247 0xba46f6a813037bb42701bfc4433c64e0c3685b5d1120c51ad77d0cc22c1cc768661f9711bf591589e6efb11aee81d413e663514414e09d19c59e70074824090a3398d6442c6a0911b91fb5523c1f41a4090695a84d6f30c70f20dc880e9e8014c00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix040 : List Nat := decodeFix 21 12 87556367 0x1120a2c0b059dc04cc27beb0290d2445a4133c2048ea54377e00fdd00251fe238b086c781e4a70ddc3c4ce32832b974899526d5a824a6de2f9a8ba0600965cd5d4341f45f002360d84ba2e0a88879bb55d820ee22811263cdcc9111dfc3b800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix041 : List Nat := decodeFix 22 12 98706935 0xf683848a04b1a3239e20ccf880252184e5a06929717109b131b945e4647795e8e3ba43a3a10a752dee1c406a1ac054174ea5e880ba71020931f8640ca99c05f907470f09714f229432541981e9c6c2a50490a6840911701b237c7b6605960c0f000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix042 : List Nat := decodeFix 23 12 110591561 0xa8252a207b41b91bca15050a3ba1068fe670ee64c044eeb46df65c1ac8a80e3712458521d60c80077a1b200c0f0010011e3a130c08042fca9fc545642e350da8057f38b0bcc79026157da74004781807e08d0543c0ace0801ac77b940e4c3ec91d800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix043 : List Nat := decodeFix 23 12 125652602 0x13c14fc90393fec95de04dd720bc3a66ee7734af6401c31f6e0e00ce4483280fc7ee08588d40109676fe12948a5845c2775e6fc10fbcc2fc72e7c3f00def50080136f8a589f6e907009d36f871edb4e0dc125cac420384c001ce3b2c086830229f3800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix044 : List Nat := decodeFix 22 12 140994164 0x6b8503ae122bd62eb821b51f81a02155ee684be6d0adabf541195d223127de5a93368192e205112846f6410864036a1e9eb198ca6761e3ba27850d30841462114b3d13c3040d00b0afbb7952dd9cc60843c8fc18d6f9603152b9842a0c2b741fc00000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix045 : List Nat := decodeFix 22 12 158748677 0x5e42fc570004c2984b91963682720086e9041d0ec04b1b9243d91c4cf02391eeba038ad88a07c06add3db1f3d503981b58ef401478104e1d8563c210be040444500fe6495e980950f9b94894a1604b50233790146c9f403f47f46f6c164efc33800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def primes : List (Nat × Nat) := [(3,0),(7,0),(11,0),(13,0),(17,14),(19,1),(23,16),(29,20),(31,23),(37,31),(41,37),(43,6),(47,28),(53,50),(59,49),(61,48),(67,39),(71,44),(73,22),(79,1),(83,72),(89,58),(97,24),(101,86),(103,58),(107,46),(109,20),(113,40),(127,79)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row000 := decodeRows primes 0x16004831100800a01892cc59708072224308b68c0c017640704f10c99d01c25625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals000 : List Nat := [1001219,1001600,1002284,1002494,1002920,1003298,1004495,1004603,1005266,1005947,1006406,1006547,1006679,1007771,1008380,1009157,1009634,1010546,1011125,1011992,1012790,1013330,1013339,1014704,1014821,1016123,1016552,1017257,1017725,1017998,1018169,1019105,1019378,1019651,1020458,1020770,1020827,1020938,1022642,1022915,1023479,1023713,1024565,1025243,1025957,1026497,1027199,1027427,1027472,1027826,1028099,1029026,1029752,1030886,1031858,1034351,1034591,1034864,1036019,1036073,1037321,1037606,1039055,1039895,1040357,1040594,1041848,1042121,1043114,1043894,1044416,1044536,1044860,1044965,1045082,1045256,1046264,1046645,1046678,1046978,1047209,1047986,1048127,1048316,1048430,1048448,1049414,1050332,1050740,1050773,1050866,1051034,1051550,1052222,1052648,1052945,1053698,1053743,1053974,1054364,1054832,1054910,1055570,1056842,1057037,1057556,1057625,1058249,1058363,1058423,1058951,1060076,1060685,1060832,1061972,1063631,1063835,1064135,1064600,1065227,1065503,1065542,1065620,1065788,1065872,1066448,1066634,1068779,1068818,1069241,1070261,1070816,1071185,1072052,1073201,1073396,1073984,1074782,1075289,1075832,1076315,1076666,1077590,1078955,1079363,1081922,1081988,1082636,1082945,1085138,1086872,1088159,1089086,1090022,1090967,1091921,1092275,1092548,1093244,1093871,1094063,1094165,1094186,1094516,1094714,1095488,1095818,1096730,1099178,1099877,1100027,1100591,1101026,1101455,1101473,1101824,1102370,1102727,1103342,1103933,1105043,1106432,1107032,1107038,1109078,1109939,1110251,1110524,1111259,1111379,1112807,1112897,1113506,1113758,1114739,1116176,1116860,1117385,1118045,1118336,1118864,1118945,1119827,1120061,1121291,1123358,1123589,1124051]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w000 : Window := ⟨1000001,1125603,2,row000.1,row000.2,vals000,632,671,AtlasPacked.projected data00⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked000 : (fix000).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band000 : Interval 1000001 1125603 := by
  apply certified w000 early high geom00 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked000
  have eq : (fix000).map LowResiduals.number = vals000 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row001 := decodeRows primes 0x1600c831101810a01896cc08180472224308b68c04013240524f10c98c01c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals001 : List Nat := [1125680,1125728,1125875,1126142,1126163,1126883,1126904,1128521,1128815,1129676,1129775,1130027,1130237,1131212,1132007,1133219,1133960,1134044,1135214,1135769,1135892,1136222,1136627,1136924,1138058,1138154,1139147,1140149,1140221,1140890,1141094,1141541,1142216,1142228,1143635,1144019,1144379,1144439,1144652,1145636,1145741,1146437,1147358,1148366,1148717,1149410,1150616,1150823,1150991,1151516,1151720,1152644,1153448,1153619,1153694,1153721,1153787,1154456,1154513,1154711,1154984,1155173,1155710,1155905,1156622,1156934,1157210,1157672,1157711,1157777,1157903,1158650,1159142,1159541,1160066,1160378,1161158,1161632,1162061,1162094,1162373,1162640,1163069,1163627,1163699,1163993,1164095,1164455,1165400,1165475,1166483,1166954,1168373,1168946,1169066,1170032,1171070,1171637,1172141,1172246,1172411,1172804,1173065,1173860,1174385,1174946,1175204,1175267,1175666,1176173,1178105,1178462,1178942,1179986,1180385,1180688,1180727,1181771,1181945,1182893,1183037,1183136,1184738,1185203,1185572,1186334,1186496,1187240,1187294,1189121,1189946,1190219,1190381,1190390,1190474,1190555,1191563,1191914,1192931,1193120,1193285,1193393,1193729,1194254,1194476,1196249,1196435,1196498,1196522,1196555,1196816,1196984,1197800,1197947,1198130,1198409,1198493,1198871,1199054,1199663,1199798,1199852,1200092,1200461,1201280,1201667,1202798,1203386,1203926,1204079,1204355,1204472,1204682,1205375,1205507,1206497,1206749,1207061,1207160,1207379,1207475,1207775,1207979,1208216,1208744,1208828,1209269,1209581,1210676,1211570,1212395,1213991,1214267,1214300,1214540,1215686,1215707,1217849,1217981,1218695,1219118,1219619,1219958,1220348,1220420,1220543,1220774,1222076,1222139,1222394,1222532,1222919,1223777,1224365,1224407,1225376,1225397,1225607,1226690,1226825,1226879,1226972,1227245,1228628,1229315,1229552,1229786,1230227,1230413,1230722,1230917,1231268,1231613,1231970,1232402,1232831,1232864,1234781,1235162,1235888,1236023,1236629,1236713,1236959,1237112,1237871,1238165,1238540,1239422,1239626,1240139,1241096,1241756,1242929,1242992,1243049,1243391,1243751,1243811,1244084,1244528,1245326,1245632,1245788,1245890,1247321,1247531,1247879,1248530,1248938,1249454,1250552,1250849,1251392,1251896,1252172,1253555,1253654,1253843,1254965,1255763,1256153,1256447,1257947,1258736,1258904,1259312,1259459,1260947,1261193,1261958,1262621,1263320,1263806,1264247,1264709,1264730,1264763,1265003,1265105,1265435,1266527,1266809]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w001 : Window := ⟨1125603,1267360,2,row001.1,row001.2,vals001,671,712,AtlasPacked.projected data01⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked001 : (fix001).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band001 : Interval 1125603 1267360 := by
  apply certified w001 early high geom01 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked001
  have eq : (fix001).map LowResiduals.number = vals001 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row002 := decodeRows primes 0x1620e8f1941810a019b6cc0008846a004308b6cc0c017640524d10889d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals002 : List Nat := [1267835,1268360,1268375,1270013,1270124,1270715,1272455,1272983,1273541,1274012,1274513,1275458,1275689,1275878,1276427,1276571,1276910,1277183,1277897,1278392,1279028,1280018,1280795,1281737,1281773,1281926,1282199,1282682,1283609,1283873,1284545,1289342,1289612,1290581,1291034,1291166,1291208,1292261,1293155,1294655,1295066,1295423,1295612,1295885,1296293,1297313,1298390,1300847,1301540,1302989,1304144,1304588,1305215,1305302,1305314,1306385,1307315,1307609,1308863,1309457,1309481,1310318,1310384,1310417,1310930,1311998,1312118,1312811,1313219,1313342,1313912,1314668,1315214,1315352,1315961,1316534,1318238,1320146,1323185,1323761,1324139,1324496,1324706,1325081,1325726,1325921,1326110,1326383,1327280,1328882,1329743,1329806,1332704,1332875,1332935,1333733,1333811,1335353,1336058,1336835,1337177,1337444,1337660,1337906,1338809,1339028,1339088,1339214,1339490,1340432,1341350,1341422,1341734,1341986,1342421,1344131,1345055,1345991,1346273,1346630,1347239,1347785,1348553,1348889,1349021,1349633,1350275,1350806,1351304,1351796,1352123,1352459,1352552,1355408,1356140,1356365,1357340,1358264,1358558,1359104,1360985,1361138,1363658,1364681,1364963,1364984,1365479,1366403,1367207,1367921,1369730,1369916,1370339,1370861,1370990,1371023,1371389,1371926,1372289,1372409,1372850,1373543,1373591,1373972,1374266,1374767,1375580,1375685,1377164,1378688,1379387,1380290,1380305,1381649,1381928,1382006,1382873,1382939,1383737,1384421,1385282,1386212,1386446,1386527,1386824,1387109,1387934,1388228,1388903,1391168,1392044,1392764,1393292,1393565,1393703,1394564,1395014,1395656,1396691,1397069,1397153,1397525,1397798,1397966,1398836,1399604,1400255,1401692,1402277,1404188,1405091,1405127,1405325,1406183,1407845,1408283,1408580,1408916,1410029,1412630,1413827,1413905,1415423,1416047,1416326,1416959,1418636,1419890,1420631,1422605,1423460,1423970,1425917,1426175,1426787,1428815]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w002 : Window := ⟨1267360,1428840,3,row002.1,row002.2,vals002,712,756,AtlasPacked.projected data02⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked002 : (fix002).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band002 : Interval 1267360 1428840 := by
  apply certified w002 early high geom02 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked002
  have eq : (fix002).map LowResiduals.number = vals002 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row003 := decodeRows primes 0x1420e841941c10803900411908847a204308b6cc0c4176407acd50899d05c34625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals003 : List Nat := [1430201,1430621,1431845,1431887,1432469,1432814,1433834,1435079,1436675,1436720,1437032,1437698,1437893,1439177,1439546,1439756,1440059,1440623,1440689,1442198,1442642,1443731,1443815,1444187,1445453,1445498,1445519,1446800,1447385,1447757,1449731,1449836,1449992,1451690,1452104,1453898,1455011,1455317,1455386,1455998,1456835,1457459,1457858,1458110,1459013,1459967,1460513,1460825,1461206,1462634,1462907,1463828,1464956,1465670,1465700,1466222,1468703,1471766,1472987,1473398,1474076,1478216,1478480,1479077,1479263,1479536,1479770,1480295,1480433,1480988,1482938,1483631,1483751,1485578,1485773,1487216,1487516,1488485,1488842,1489409,1492760,1493963,1496351,1496855,1497779,1498997,1499585,1502741,1503644,1504949,1505969,1506158,1506368,1506515,1508561,1509401,1509623,1511240,1511711,1512488,1512884,1513874,1514060,1514138,1514420,1514705,1516202,1516205,1517801,1518344,1518800,1519163,1520066,1520087,1521284,1521812,1522064,1525247,1525673,1526033,1526282,1527815,1528277,1528343,1529036,1529582,1529720,1530020,1530077,1531910,1533425,1533590,1535819,1536551,1537223,1538150,1538465,1538777,1538855,1539086,1540283,1541039,1541108,1543475,1543904,1544177,1544636,1546352,1546697,1547576,1547906,1548011,1549949,1550015,1550222,1551665,1552568,1553561,1554572,1555199,1555388,1556642,1556648,1557113,1558049,1558244,1559759,1561031,1561577,1562039,1563053,1563326,1565210,1565567,1566575,1566659,1566827,1567256,1567442,1568870,1569431,1572686,1572713,1573472,1574345,1574480,1574666,1576265,1578047,1578323,1578971,1579496,1580309,1580582,1580654,1581662,1582325,1582436,1582877,1583060,1583510,1585040,1585106,1585334,1586030,1588064,1588079,1589285,1589318,1590188,1590977,1591424,1591445,1592699,1592993,1593653,1593875,1594316,1594973,1595102,1596884,1597073,1597550,1598606,1599461,1599692,1600532,1600538,1601507,1602956,1603346,1606295,1607174,1608668,1610537,1610969,1611503,1611608]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w003 : Window := ⟨1428840,1612023,3,row003.1,row003.2,vals003,756,803,AtlasPacked.projected data03⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked003 : (fix003).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band003 : Interval 1428840 1612023 := by
  apply certified w003 early high geom03 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked003
  have eq : (fix003).map LowResiduals.number = vals003 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row004 := decodeRows primes 0x90000000010202088041411883900415968847a624308b6d40c6056505acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals004 : List Nat := [1613510,1613741,1613852,1615652,1615763,1616393,1617404,1620617,1622462,1623407,1625402,1627706,1628951,1632815,1633382,1633784,1635035,1636346,1637711,1640336,1640747,1641155,1645367,1649819,1649849,1652705,1652726,1654145,1654802,1655510,1657133,1658750,1659590,1659719,1660592,1661963,1662845,1663517,1663874,1665428,1665722,1668497,1669313,1669748,1670567,1671455,1671596,1673219,1675943,1676075,1677002,1677296,1678280,1678484,1678946,1679450,1679849,1682189,1683824,1684835,1684979,1685777,1686008,1687955,1689551,1690607,1691975,1692323,1694240,1698188,1700060,1701992,1702634,1707029,1707071,1707275,1707536,1707767,1709900,1711202,1711397,1712093,1712111,1713539,1714646,1716314,1716641,1717193,1718351,1718414,1719506,1719644,1720955,1721576,1722740,1723958,1724462,1727624,1727855,1733240,1735484,1735550,1735946,1737998,1738775,1739285,1739825,1739846,1740329,1740335,1740485,1740758,1741343,1742933,1745501,1745837,1746656,1747433,1747496,1748918,1749050,1751111,1751423,1753355,1755374,1757996,1760531,1760888,1760960,1762967,1764122,1765703,1765976,1768721,1770128,1770170,1771052,1772006,1772171,1772963,1774127,1774517,1774811,1777247,1777331,1778243,1778345,1778402,1778555,1779797,1780217,1780382,1780466,1781348,1781708,1783799,1783934,1784261,1787264,1788785,1790234,1791008,1791653,1792775,1793438,1796342,1796651,1798184,1799696,1800563,1801172,1801952,1804553,1805858,1806359,1807277,1809950,1814438,1816691,1817987,1818140,1818710]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w004 : Window := ⟨1612023,1819023,3,row004.1,row004.2,vals004,803,853,AtlasPacked.projected data04⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked004 : (fix004).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band004 : Interval 1612023 1819023 := by
  apply certified w004 early high geom04 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked004
  have eq : (fix004).map LowResiduals.number = vals004 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row005 := decodeRows primes 0x9040000001020a08a041411883982cd58088468220228b4d40c2056501acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals005 : List Nat := [1819109,1819772,1821335,1822511,1822637,1823729,1827185,1827422,1828304,1828514,1828766,1829123,1829189,1829600,1829735,1830320,1830890,1834187,1836581,1836917,1837274,1837652,1838471,1840295,1840646,1840988,1841948,1842059,1843826,1844477,1844897,1845986,1848401,1848857,1849571,1852244,1853399,1853882,1853960,1854368,1854851,1858040,1858757,1859126,1859153,1860185,1860857,1860920,1861403,1862009,1863650,1863872,1864784,1865069,1865498,1865621,1865957,1867220,1868039,1870241,1871180,1872491,1873790,1875800,1876262,1876730,1877024,1877111,1880147,1885628,1886531,1887713,1888358,1889429,1890677,1891304,1891367,1891445,1893911,1895924,1896548,1897079,1898363,1899908,1902689,1903379,1903394,1903886,1904831,1905104,1907117,1908191,1908818,1909022,1909364,1910879,1914470,1914545,1916126,1918835,1920278,1920284,1923113,1923386,1924862,1925129,1925780,1927298,1928825,1929035,1929251,1929443,1929947,1930070,1930220,1930829,1930967,1931165,1932941,1933487,1934411,1934705,1935104,1935134,1935236,1935251,1935425,1935761,1937204,1938107,1939352,1939754,1941032,1941866,1942223,1943387,1944434,1945400,1945415,1946390,1948004,1948802,1949957,1950314,1952186,1952576,1953605,1955159,1955399,1956470,1956740,1956953,1958696,1959197,1962980,1963685,1965182,1965479,1966820,1966949,1967612,1968269,1969049,1969322,1970048,1970264,1970447,1970537,1971209,1973669,1974065,1976714,1978118,1980533,1980911,1982276,1982381,1983602,1984043,1984370,1989158,1989815,1990943,1991468,1991624,1991729,1991762,1992020,1992275,1992527,1992989,1993283,1993682,1994303,1994375,1995584,1996598,1996802,1996895,1998650,1999685,2000906,2001827,2002184,2002394,2003081,2005547,2005649,2005937,2005958,2006315,2007014,2008694,2010374,2011364,2012939,2013041,2016206,2017157,2018000,2018399,2019218,2019881,2020937,2021003,2021255,2021918,2024291,2024384,2025098,2025383,2025644,2026568,2026628,2028245,2029772,2030045,2030180,2031353,2032508,2033432,2037527,2038298,2038391,2038475,2039735,2040635,2041331,2041433,2042402,2042549,2043326,2043443,2044754,2046074,2046956,2048744,2049155,2049407,2049647,2050190,2052059]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w005 : Window := ⟨1819023,2052090,3,row005.1,row005.2,vals005,853,906,AtlasPacked.projected data05⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked005 : (fix005).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band005 : Interval 1819023 2052090 := by
  apply certified w005 early high geom05 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked005
  have eq : (fix005).map LowResiduals.number = vals005 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row006 := decodeRows primes 0x400002009040200201420e0bb041c11883920455908846a220328b4940c0072502acb50c89d05c3562de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals006 : List Nat := [2052221,2057501,2058257,2059514,2059745,2060270,2060369,2061068,2061419,2062517,2064893,2065709,2066612,2067581,2068622,2070659,2072612,2073311,2074355,2075813,2077721,2078282,2079380,2081627,2081726,2082482,2083223,2084651,2087654,2087864,2088371,2088686,2094221,2095112,2098553,2100152,2101118,2103671,2106422,2107166,2109677,2109698,2111093,2111471,2112512,2113394,2113604,2113667,2113802,2115605,2116508,2118191,2119379,2119532,2119994,2120051,2120102,2120792,2120876,2123294,2126672,2130956,2131586,2131841,2135495,2135891,2136209,2136461,2136599,2137145,2137991,2138309,2138684,2139167,2141093,2141618,2142887,2143433,2144096,2145908,2148449,2150132,2150822,2151257,2152208,2152589,2155163,2155526,2158088,2158595,2162309,2163698,2165705,2167559,2168528,2170661,2170892,2171942,2172224,2172728,2174156,2174798,2174951,2175938,2176067,2177471,2177915,2178641,2179103,2179994,2184290,2186390,2187701,2187722,2190296,2190725,2191052,2191604,2199272,2199689,2201645,2201873,2203199,2206955,2207189,2209931,2210360,2212898,2214452,2215925,2217962,2218142,2219696,2221361,2224283,2225039,2226122,2226527,2226716,2229797,2230139,2230289,2230700,2231129,2233415,2234444,2235341,2235560,2237156,2239247,2240114,2240390,2241755,2244296,2246627,2246753,2246984,2250323,2250845,2251079,2251112,2251706,2252423,2254394,2255762,2256161,2258240,2258882,2259311,2260085,2260982,2263403,2263973,2265581,2266190,2266196,2266652,2267009,2268758,2269013,2269199,2271398,2273171,2276753,2277476,2278139,2278967,2279756,2280743,2283179,2284466,2284544,2288498,2289065,2289296,2289395,2295380,2295653,2297591,2297606,2300681,2301140,2301518,2304272,2305313,2305718,2307146,2308778,2309291,2310509,2311328,2312462,2312819]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w006 : Window := ⟨2052090,2313610,3,row006.1,row006.2,vals006,906,962,AtlasPacked.projected data06⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked006 : (fix006).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band006 : Interval 2052090 2313610 := by
  apply certified w006 early high geom06 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked006
  have eq : (fix006).map LowResiduals.number = vals006 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row007 := decodeRows primes 0x401006029040a00201420a0aa041c11883920455908847a6203a8b0950c2076506a4b50c99d0583562de8b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals007 : List Nat := [2315426,2316071,2318237,2318885,2320064,2320970,2321681,2321945,2323151,2325101,2325650,2325758,2327069,2327258,2328098,2328257,2331533,2333231,2333528,2334362,2335160,2335790,2336021,2337092,2338724,2338892,2339237,2340311,2340773,2341172,2342786,2343932,2346704,2347784,2348558,2349488,2351660,2351891,2352551,2352554,2353997,2354285,2355053,2355440,2355911,2356481,2356496,2356769,2357099,2357738,2358821,2360555,2363279,2363723,2364218,2366054,2366219,2369519,2371133,2371430,2373458,2376152,2376734,2377007,2377121,2377286,2378252,2378309,2378594,2379116,2379284,2381552,2382782,2384531,2385290,2386310,2386403,2386910,2388065,2389943,2390438,2391362,2391881,2393135,2394164,2396294,2396378,2396600,2397365,2397449,2399876,2403620,2406440,2406608,2407268,2407778,2409725,2410997,2411330,2412299,2414492,2414525,2416202,2417627,2418446,2419889,2420006,2420888,2421275,2421308,2424353,2424509,2425022,2425685,2426240,2426324,2427395,2427917,2428016,2428814,2429171,2429345,2429810,2429996,2430482,2430794,2432348,2433485,2433833,2434358,2434847,2435729,2437697,2438588,2439953,2440733,2441987,2442338,2443583,2445416,2445728,2446274,2446883,2447399,2449904,2450192,2452283,2452712,2453999,2455451,2456336,2456900,2457740,2458514,2458982,2459441,2461385,2463095,2463317,2463632,2464226,2464295,2464955,2465807,2466434,2467592,2469140,2469308,2470256,2471114,2472368,2472479,2472836,2473430,2474348,2474552,2474816,2478617,2479661,2482763,2483435,2484623,2485610,2485799,2489231,2490227,2491400,2492411,2493422,2494502,2495180,2495666,2497085,2498858,2498966,2501150,2503565,2503793,2503958,2505392,2505476,2509361,2509466,2510720,2511518,2511944,2512106,2512436,2512802,2513066,2514170,2515952,2517875,2518574,2519120,2522633,2523761,2524817,2524916,2524979,2527082,2527535,2527940,2530160,2530916,2530943,2533925,2535191,2535374,2535737,2536661,2537225,2537879,2538443,2539001,2540588,2541218,2541899,2542121,2543012,2544167,2545436,2546195,2547317,2547848,2549909,2550623,2551139,2552300,2552405,2553692,2554385,2554445,2555009,2556023,2556233,2556956,2558081,2559758,2562449,2563388,2563394,2565782,2566607,2567153,2567381,2570060,2570522,2571599,2572496,2572502,2574113,2574206,2575532,2577209,2578322,2578406,2578430,2578892,2578949,2579774,2580320,2580419,2583359,2584955,2585399,2586125,2587643,2588078,2588189,2590352,2590607,2591027,2591738,2593421,2593985,2595449,2595602,2597645,2599640,2601635,2602511,2603714,2604773,2605172,2605367,2605514,2606327,2606558,2606966,2608436,2608616,2609294,2609330,2609528,2610287,2610749]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w007 : Window := ⟨2313610,2611210,3,row007.1,row007.2,vals007,962,1022,AtlasPacked.projected data07⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked007 : (fix007).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band007 : Interval 2313610 2611210 := by
  apply certified w007 early high geom07 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked007
  have eq : (fix007).map LowResiduals.number = vals007 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row008 := decodeRows primes 0x800000000002000000001401006029240a00205400a0aa049c118839a2c51808805a4203a8b4d50c2076502acb10c09d04811625e8b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals008 : List Nat := [2611640,2611925,2613047,2613383,2613500,2613551,2615924,2616248,2616371,2616476,2616689,2616986,2617730,2618516,2619821,2619944,2621207]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w008 : Window := ⟨2611210,2621440,1,row008.1,row008.2,vals008,1022,1085,AtlasPacked.projected data08⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked008 : (fix008).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band008 : Interval 2611210 2621440 := by
  apply certified w008 early high geom08 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked008
  have eq : (fix008).map LowResiduals.number = vals008 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row009 := decodeRows primes 0x800000000002000000001401006029240a00205400a0aa049c118839a2c51808805a4203a8b4d50c2076502acb50c99d05c35625e8b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals009 : List Nat := [2621474,2621930,2622548,2625947,2627315,2627348,2630279,2632946,2633615,2634374,2634410,2634803,2636138,2636450,2638001,2638694,2638763,2639414,2640137,2640668,2641136,2642417,2643182,2643320,2644106,2644178,2648462,2649116,2649410,2652011,2652791,2655392,2655728,2657069,2658584,2660201,2661002,2662802,2662976,2663138,2663270,2664107,2664569,2665064,2670137,2673578,2674226,2675060,2675450,2675786,2678321,2681330,2684558,2685770,2686610,2687618,2689151,2689475,2692259,2692544,2692601,2692748,2696549,2696990,2697473,2697857,2698130,2698316,2699420,2700176,2702582,2709782,2711312,2712356,2714399,2714729,2715281,2715800,2716178,2717795,2717933,2719403,2721014,2721080,2725319,2726111,2726414,2727224,2727950,2730386,2730407,2731559,2731787,2732810,2733503,2734223,2736506,2737094,2738291,2739710,2741231,2741912,2742398,2742944,2743595,2743799,2744198,2744642,2745872,2746859,2747036,2747963,2748056,2748245,2749238,2753276,2754515,2754593,2754683,2755538,2758754,2758871,2760140,2760845,2761823,2763518,2764415,2764844,2767280,2767892,2769275,2770091,2774789,2776343,2778284,2780072,2780528,2782106,2782433,2783978,2784521,2786393,2786561,2787284,2787872,2789936,2791700,2794094,2794361,2795207,2798174,2801870,2801996,2803664,2804258,2804954,2804975,2805428,2805944,2806658,2808881,2810201,2814017,2815016,2816228,2816291,2820053,2820716,2820749,2821136,2822759,2823164,2823563,2824607,2825084,2825195,2828297,2828381,2829452,2829863,2832971,2833484,2834714,2835572,2837579,2837690,2838890,2839271,2839457,2841485,2843429,2844740,2844770,2845160,2845673,2845907,2846387,2847932,2849687,2850059,2850347,2850956,2851175,2851808,2851868,2851910,2856281,2856941,2857079,2859092,2859239,2860922,2861336,2862077,2862599,2864354,2864639,2866460,2866874,2867243,2869106,2869382,2869424,2869994,2870789,2872733,2874044,2874341,2875661,2878472,2878991,2880083,2880809,2881475,2881511,2881877,2884535,2885783,2886914,2889314,2891282,2891444,2891828,2892272,2892515,2894732,2896448,2896952,2897795,2900039,2900390,2900543,2901872,2902646,2902943,2903972,2905439,2908076,2908760,2910203,2911001,2915390,2915522,2916392,2917874,2918330,2918354,2918771,2920487,2920538,2922461,2924855,2925401,2926085,2928956,2930420,2930432,2930867,2931041,2933225,2935259,2936075,2937677,2938493,2939120,2939462,2940794,2940845,2941496]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w009 : Window := ⟨2621440,2943063,3,row009.1,row009.2,vals009,1022,1085,AtlasPacked.projected data08⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked009 : (fix009).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band009 : Interval 2621440 2943063 := by
  apply certified w009 early high geom08 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked009
  have eq : (fix009).map LowResiduals.number = vals009 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row010 := decodeRows primes 0x44040820000200002000000003401026229242a00245420e8ba049c158839a2c50128805a2243a8b699080032502acb50c99d05c37625e8b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals010 : List Nat := [2946914,2948384,2950712,2950778,2950880,2951789,2951987,2952293,2954093,2956847,2959196,2960345,2962163,2962748,2964860,2965553,2965826,2967935,2969345,2970476,2970740,2971004,2971130,2977145,2979833,2983307,2988611,2991068,2993912,2995739,2997395,2998187,2999774,3003218,3003773,3006512,3006704,3008561,3011816,3011825,3011927,3012782,3018221,3027503,3028079,3030338,3033530,3036734,3040130,3040439,3041099,3041855,3042308,3042548,3043241,3045311,3046205,3046409,3047054,3047963,3049016,3049331,3051707,3057524,3058226,3058883,3059318,3060836,3061613,3062498,3062981,3064496,3065519,3068999,3070307,3072842,3074510,3074822,3075698,3075836,3078125,3080492,3084740,3085301,3086939,3089501,3089612,3089927,3090071,3091217,3091580,3094688,3095618,3097067,3098783,3101096,3101471,3106673,3106685,3107246,3107795,3108506,3110924,3111158,3112349,3114065,3114581,3115547,3116618,3116864,3119594,3120791,3122381,3124157,3128417,3129827,3130034,3131126,3133919,3136715,3138089,3140000,3142193,3142697,3144191,3145502,3147986,3148610,3148637,3148715,3150575,3151118,3154280,3158759,3163301,3166784,3167162,3169406,3172097,3176183,3179039,3181034,3181106,3182552,3184547,3189257,3189734,3193475,3193517,3195461,3195935,3198623,3200885,3201740,3202361,3202403,3202418,3203678,3205784,3207059,3207905,3211337,3215000,3217223,3217355,3218225,3220775,3225062,3229157,3231161,3231266,3231776,3237704,3238826,3239987,3245153,3245798,3247415,3247865,3250340,3250466,3251663,3251894,3252791,3254078,3254315,3254861,3255029,3256223,3260861,3261074,3263093,3265193,3267731,3268952,3269285,3270074,3270347,3270893,3271109,3273467,3273971,3276353,3276674,3277115,3277514,3278138,3284069,3284408,3284807,3285749,3285980,3286853,3287888,3288944,3291437,3293978,3294212,3294758,3297863,3297920,3298916,3299774,3301373,3307886,3308783,3308861,3309146,3310196,3310994,3317060,3317729]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w010 : Window := ⟨2943063,3317760,4,row010.1,row010.2,vals010,1085,1152,AtlasPacked.projected data09⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked010 : (fix010).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band010 : Interval 2943063 3317760 := by
  apply certified w010 early high geom09 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked010
  have eq : (fix010).map LowResiduals.number = vals010 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row011 := decodeRows primes 0x80008000044041860000200002000000003421926239362a0824d420e8bb049c110811828d0178805a2241a8508d006026502acb50c99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals011 : List Nat := [3324869,3332933,3332975,3334901,3340934,3342701,3345422,3347255,3349712,3352127,3354893,3356117,3356846,3357506,3359288,3359648,3360653,3368657,3368804,3375290,3381128,3381299,3383207,3385898,3386840,3389384,3393596,3395765,3403256,3408554,3412316,3417164,3421589,3422330,3424508,3426134,3426341,3426356,3430985,3449339,3450302,3450431,3458219,3459998,3464849,3466781,3472640,3473528,3474551,3477458,3481025,3482075,3482306,3483356,3484700,3489782,3495446,3497051,3497126,3497555,3500360,3505511,3507887,3509369,3513065,3516992,3518954,3522374,3530117,3531449,3535586,3537467,3538082,3543692,3544175,3546461,3547112,3550907,3553790,3555536,3556562,3558047,3559565,3559883,3560840,3560996,3562400,3568343,3580211,3591899,3594236,3597674,3599195,3605198,3607238,3607970,3609902,3610934,3611435,3612992,3613451,3616742,3619388,3620909,3621536,3626213,3630548,3632393,3642572,3643313,3644639,3648599,3656249,3658133,3660533,3671414,3671930,3674459,3676151,3676445,3678278,3678986,3679454,3680696,3682919,3692204,3698264,3703985,3705782,3709715,3709760,3710306,3714644,3722036,3722546,3726539,3727265,3731591,3735443,3736280,3744032]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w011 : Window := ⟨3317760,3745440,4,row011.1,row011.2,vals011,1152,1224,AtlasPacked.projected data10⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked011 : (fix011).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band011 : Interval 3317760 3745440 := by
  apply certified w011 early high geom10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked011
  have eq : (fix011).map LowResiduals.number = vals011 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row012 := decodeRows primes 0x1800080100c4045860000a00022000400283425927239362a0824402068fb801c15081186cd5978807a2242a8765d046066502acf50d99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals012 : List Nat := [3746027,3748253,3750470,3750896,3755834,3765746,3774704,3778673,3783818,3786044,3790958,3793991,3809864,3822695,3824312,3829460,3832139,3842057,3846533,3848927,3857852,3862766,3867509,3868406,3889385,3894707,3896819,3899828,3903917,3907115,3908105,3908264,3908987,3915602,3919127,3924776,3928766,3930008,3931958,3939374,3941066,3941108,3949874,3953441,3957326,3961457,3961730,3965708,3968156,3973538,3982820,3983171,3991895,3993461,4004009,4004747,4012517,4013096,4018094,4024316,4025654,4035755,4044332,4045739,4052102,4052177,4052288,4055138,4058162,4069271,4070258,4078853,4081724,4084376,4089629,4090721,4097651,4104812,4109234,4120352,4123586,4130327,4141037,4151738,4153649,4158647,4159634,4169657,4173095,4175804,4180643,4182176,4193474,4196099,4199960,4202369,4204958,4212854,4213982,4217978,4218272]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w012 : Window := ⟨3745440,4225000,4,row012.1,row012.2,vals012,1224,1300,AtlasPacked.projected data11⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked012 : (fix012).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band012 : Interval 3745440 4225000 := by
  apply certified w012 early high geom11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked012
  have eq : (fix012).map LowResiduals.number = vals012 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row013 := decodeRows primes 0x3800080102c4045860000a0006204044068b4a5b27211322a080c922068fb801c15a831b6cd1978807a2243a8f65d046026106a8f50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals013 : List Nat := [4225688,4229003,4231853,4237385,4237907,4242101,4251635,4271867,4272812,4279823,4283450,4285979,4292528,4296311,4300280,4300376,4306664,4316090,4352126,4354100,4363214,4369349,4369991,4380395,4384889,4394855,4397984,4410950,4431569,4433522,4437179,4446899,4459145,4470329,4487768,4490225,4493123,4495181,4498412,4502864,4506521,4509503,4523759,4531910,4532225,4539125,4546253,4546265,4549946,4550864,4561412,4568765,4570421,4571885,4579724,4587347,4595069,4597547,4630502,4631366,4643147,4651358,4656836,4658054,4667288,4687226,4718009,4718222,4724288,4730021,4730351,4736630,4750895]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w013 : Window := ⟨4225000,4767903,4,row013.1,row013.2,vals013,1300,1381,AtlasPacked.projected data12⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked013 : (fix013).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band013 : Interval 4225000 4767903 := by
  apply certified w013 early high geom12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked013
  have eq : (fix013).map LowResiduals.number = vals013 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row014 := decodeRows primes 0xb800480102c5867870010a000ea4404c069b4a5b27299322a082dd220e0fb841c15a839a6cc595880602243a8f6cd006026107acf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals014 : List Nat := [4778552,4786274,4803563,4803914,4812671,4816961,4831304,4878785,4886087,4894367,4896449,4921373,4941848,4944950,4963880,4992158,5033885,5056802,5071124,5073155,5075570,5089730,5093987,5117261,5137415,5151974,5153888,5166719,5175098,5177408,5179718,5187506,5207354,5212919,5223293,5228765,5233952,5237879,5268728,5274734,5275685,5284172,5287721,5302580,5322410,5325227,5337923,5348579]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w014 : Window := ⟨4767903,5380223,4,row014.1,row014.2,vals014,1381,1467,AtlasPacked.projected data13⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked014 : (fix014).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band014 : Interval 4767903 5380223 := by
  apply certified w014 early high geom13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked014
  have eq : (fix014).map LowResiduals.number = vals014 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row015 := decodeRows primes 0x1000400000000040b800e80923d58778f0410a500ea4404c0e98084b26281322b002d922068fb901c15a839b6cd4978847a4242a8f6dd046026507acf50c99d25c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals015 : List Nat := [5396687,5404787,5427746,5453486,5455235,5499860,5520707,5601962,5603834,5631173,5645657,5685452,5691878,5779328,5786930,5788613,5796992,5803313,5808344,5808575,5816225,5822078,5853494,5855540,5869418,5911370,5944571,5951762,5985215,5989037,5991134,6010013,6010322,6011483,6049244,6065552]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w015 : Window := ⟨5380223,6068410,4,row015.1,row015.2,vals015,1467,1558,AtlasPacked.projected data14⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked015 : (fix015).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band015 : Interval 5380223 6068410 := by
  apply certified w015 early high geom14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked015
  have eq : (fix015).map LowResiduals.number = vals015 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row016 := decodeRows primes 0x40000001000000200000000000a00010014000000000c0b800e8096bd58778f0410b500ea440c40e0a084ba6299322b082d9620e8f1901801a00036484878807a6242a8725d04613650facf50d99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals016 : List Nat := [6070958,6075452,6079376,6085481,6087002,6133781,6157517,6159092,6160346,6161216,6223247,6230243,6232427,6238697,6247601,6270185,6304406,6331097,6334403,6356996,6360527,6361127,6361976,6365105,6366902,6369053,6380666,6401306,6405548,6431567,6476753,6497864,6506978,6527909,6565205,6576320,6576866,6584870,6588944,6590957,6608621,6611237,6616517,6647042,6671948,6709796,6752573,6763997,6766961,6776171,6810743,6842600]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w016 : Window := ⟨6068410,6847563,5,row016.1,row016.2,vals016,1558,1655,AtlasPacked.projected data15⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked016 : (fix016).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band016 : Interval 6068410 6847563 := by
  apply certified w016 early high geom15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked016
  have eq : (fix016).map LowResiduals.number = vals016 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row017 := decodeRows primes 0x1000008000000000000000040402001100008200000000082a00210034000000004c0a08068186bd18331d04101500ca440c40e02084baf299322b002dd220a060900815a811364d5878847a6243a8725d04407450facf50d99d25c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals017 : List Nat := [6849104,6881339,6911222,6939476,6955583,6957890,6976517,6982946,6987164,6990800,7005392,7038509,7065959,7096262,7108859,7116041,7163942,7170887,7175801,7201211,7242317,7264337,7295318,7331525,7335821,7369346,7382072,7383302,7385597,7397162,7407878,7422413,7435577,7449188,7453049,7487114,7491269,7512101,7523423,7537976,7555784,7560464,7569644,7594625,7617983,7629632,7641695,7665485,7669352,7677035,7692617,7712444]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w017 : Window := ⟨6847563,7726410,5,row017.1,row017.2,vals017,1655,1758,AtlasPacked.projected data16⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked017 : (fix017).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band017 : Interval 6847563 7726410 := by
  apply certified w017 early high geom16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked017
  have eq : (fix017).map LowResiduals.number = vals017 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row018 := decodeRows primes 0x1000008000800080200000040442001108008200000000882a00210834000000024c02080a80863d12311d04109100ca0c0c40e8a4a4bae0a81021002d9220a0fb909815a819364d587884524243a062dd04607650facf50d99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals018 : List Nat := [7728290,7738904,7745138,7746293,7795475,7798940,7803857,7891823,7893077,7909445,7917311,7937291,7964252,7975028,7980143,8000732,8003441,8003837,8012273,8027528,8058125,8060726,8062238,8091599,8101910,8108138,8135885,8146031,8160245,8180048,8219447,8278268,8343701,8343989,8345648,8353271,8359997,8383931,8388704,8407457,8464934,8470646,8495387,8567414,8569325,8595359,8602247,8610962,8630099,8632412,8635142,8643806,8660468,8671673,8681942,8682299,8683505,8686505,8711624]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w018 : Window := ⟨7726410,8714223,5,row018.1,row018.2,vals018,1758,1867,AtlasPacked.projected data17⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked018 : (fix018).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band018 : Interval 7726410 8714223 := by
  apply certified w018 early high geom17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked018
  have eq : (fix018).map LowResiduals.number = vals018 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row019 := decodeRows primes 0x40100020000000004100080040000000100000c0008010c0200200040442001168008200008200c82a00212834000000825c12880ec0823d12219d06119500ca0c0c40e3b484bae0b81001081d1220a0f9908805a809364c4878847a4243a8e4dd0c6076507acf50d99d05c3562de8b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals019 : List Nat := [8746319,8759924,8763728,8772653,8779598,8782310,8785079,8796896,8914109,8938676,8938718,8967737,9053438,9057344,9060200,9076121,9141875,9152531,9200201,9217049,9236783,9247325,9279716,9283181,9309869,9311213,9352544,9370562,9379109,9391007,9410858,9453890,9463427,9463694,9464894,9512060,9576449,9618113,9643181,9676292,9687884,9698984,9748910,9762191,9767222,9777881,9819266]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w019 : Window := ⟨8714223,9830723,5,row019.1,row019.2,vals019,1867,1983,AtlasPacked.projected data18⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked019 : (fix019).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band019 : Interval 8714223 9830723 := by
  apply certified w019 early high geom18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked019
  have eq : (fix019).map LowResiduals.number = vals019 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row020 := decodeRows primes 0x20000000800000040180021800000004100084040000400100000d0008010e0a0020004464200116800a220408200c82a04a12834000010825c1a888ec0963d12339d06119500ca0c0840c234000a82b81201083d0220a0f0800005a809364c5878847a6241a8e4dd0c6076507a8f50c99d05c35625e8b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals020 : List Nat := [9853583,9899489,9919379,9936482,9942287,9951758,9974366,9997886,10009742,10013789,10020071,10030091,10034384,10037351,10042889,10075448,10079996,10106843,10109669,10118426,10151249,10161209,10165829,10172051,10181102,10193972,10204265,10206194,10222481,10266299,10307426,10315751,10355978,10356131,10361090,10372301,10377410,10382942,10383284,10403975,10418381,10424930,10430705,10434251,10444178,10445993,10477343]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w020 : Window := ⟨9830723,10485760,4,row020.1,row020.2,vals020,1983,2106,AtlasPacked.projected data19⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked020 : (fix020).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band020 : Interval 9830723 10485760 := by
  apply certified w020 early high geom19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked020
  have eq : (fix020).map LowResiduals.number = vals020 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row021 := decodeRows primes 0x20000000800000040180021800000004100084040000400100000d0008010e0a0020004464200116800a220408200c82a04a12834000010825c1a888ec0963d12339d06119500ca0c0840c234000a82b81201083d0220a0f0800005a809364c5878847a6241a8e4dd0c6076507a8f50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals021 : List Nat := [10529822,10562330,10569617,10604624,10617722,10634480,10634552,10637483,10647530,10669073,10714181,10772330,10803392,10809881,10834379,10839419,10842758,10865060,10910135,10937573,10939967,10962572,10982009,10999844,11001230,11031851,11034131,11036525,11081810]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w021 : Window := ⟨10485760,11088090,4,row021.1,row021.2,vals021,1983,2106,AtlasPacked.projected data19⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked021 : (fix021).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band021 : Interval 10485760 11088090 := by
  apply certified w021 early high geom19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked021
  have eq : (fix021).map LowResiduals.number = vals021 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row022 := decodeRows primes 0x21800000004900884040140400100000d0008412e0a002000446c208316800a220408200cc2b24a12834102018825c02888ec0863f58339f06118512ca040cc04a14000880b81029083d1220a0f9948015a829364c505000706243a8f6dd0c6076507acf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals022 : List Nat := [11170178,11172782,11211392,11243774,11490104,11538602,11554133,11587172,11610770,11706005,11716847,11717582,11729870,11798594,11809418,11828540,11900432,11962739,12033317,12048710,12048893,12218579,12282086,12306248,12325211,12385544,12434483,12435692]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w022 : Window := ⟨11088090,12510423,5,row022.1,row022.2,vals022,2106,2237,AtlasPacked.projected data20⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked022 : (fix022).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band022 : Interval 11088090 12510423 := by
  apply certified w022 early high geom20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked022
  have eq : (fix022).map LowResiduals.number = vals022 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row023 := decodeRows primes 0x28000000c000000461a4021800000084900887040140400104000d1808412e0a0020c0446c248316800a230438200cc2b24a1293410201aa25c13888c40840b5211930201811028080cc0ea348418e0b01429083c1220a0f9949014a829324d515884786243a8f4dd046074507acf50c99d05c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals023 : List Nat := [12526355,12530264,12543347,12551108,12579059,12699377,12706823,12719726,12755507,12836843,13081022,13157744,13160318,13225088,13318028,13328402,13371746,13401218,13458044,13473899,13558697,13632218,13650002,13662206,13705508,13707293,13758608,13959542,13959692]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w023 : Window := ⟨12510423,14113440,6,row023.1,row023.2,vals023,2237,2376,AtlasPacked.projected data21⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked023 : (fix023).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band023 : Interval 12510423 14113440 := by
  apply certified w023 early high geom21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked023
  have eq : (fix023).map LowResiduals.number = vals023 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row024 := decodeRows primes 0x28400000c090000461a44218000004c4910887060148c00104800d1808432e0a0020c9456c258316800a238438200ec3ba4e3293598201aa25c19888040800352119706119110aa4c0c404820a4088099162b082c160080a9949804a0113049595884786203a8b4dd0d61765072cf50c99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals024 : List Nat := [14226221,14611985,14629205,14710211,14784005,14847458,14861765,14929199,15048731,15221225,15372278,15634160,15724481,15840701,15847739]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w024 : Window := ⟨14113440,15926440,6,row024.1,row024.2,vals024,2376,2524,AtlasPacked.projected data22⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked024 : (fix024).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band024 : Interval 14113440 15926440 := by
  apply certified w024 early high geom22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked024
  have eq : (fix024).map LowResiduals.number = vals024 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row025 := decodeRows primes 0x428410000c090000461a6c218000004c4918887869148c90184800d1828432e4a0020c9c56c378396808b239438240ec3ba4e0000498201300301b8880408693523397061191102a4c0cc04a30a408e0b9142b083d52208081908815a81936495158847a6243a8b6dd0c61765072c750c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals025 : List Nat := [16022792,16051577,16227221,16315511,16389929,16403579,16423130,16498949,16563545,16569107,16607876,16617659,16672400,16713779,16718147,16773620,16832489,16893476,17094443,17299028,17444030,17505260,17698739,17905652]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w025 : Window := ⟨15926440,17969403,6,row025.1,row025.2,vals025,2524,2681,AtlasPacked.projected data23⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked025 : (fix025).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band025 : Interval 15926440 17969403 := by
  apply certified w025 early high geom23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked025
  have eq : (fix025).map LowResiduals.number = vals025 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row026 := decodeRows primes 0x438610040c090004461a6c218020084d499888786914acd0984800d1828c32e4a0080c8852805a2800002200008100000014e1293498281302741b8880c086bf521397060191102a4c0cc0ca34a518f228160108391220a8ab948c15a83136cd5158807a6243a8f6d90c4176407ac350c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals026 : List Nat := [18075368,18332858,18376004,18418241,18904091,19082579,19170755,19211201,19441277,19605155,19860011,19965710,19975016,20019086,20068856,20178212,20212022]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w026 : Window := ⟨17969403,20277760,6,row026.1,row026.2,vals026,2681,2848,AtlasPacked.projected data24⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked026 : (fix026).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band026 : Interval 17969403 20277760 := by
  apply certified w026 early high geom24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked026
  have eq : (fix026).map LowResiduals.number = vals026 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row027 := decodeRows primes 0x438712040d090004661a6c218a200c4d4b98887a6914bcd0884800538a0c272c20084c88128022184808a238098b48c43bf4e3212498281302741988800094bb5213170601b1102a4c0c404834a51af2283629083d00000000000415a819b64d597884722242a0e6c90c4176407acf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals027 : List Nat := [20318777,20373845,20952860,21119213,21205469,21275945,21335141,21644222,21730208,21787895,22073642,22115180,22154879,22550846,22588520,22630085,22694138]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w027 : Window := ⟨20277760,22891690,6,row027.1,row027.2,vals027,2848,3026,AtlasPacked.projected data25⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked027 : (fix027).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band027 : Interval 20277760 22891690 := by
  apply certified w027 early high geom25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked027
  have eq : (fix027).map LowResiduals.number = vals027 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row028 := decodeRows primes 0x438732050d090204661e6d0008202c4d02b8803829003808885800420288010c00084a8012400a296808b218098b48c433f4e201049828130264198880c096bf5253970201b1106a4c0080eab48418c2a92209083d9620e0ab909c15a81986cd5970847a6241a8d6cd0c617650facf50c99d25c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals028 : List Nat := [23293916,23294771,23491058,23503478,23655686,23719232,24228773,24287189,24407861,24434006,24616091,24735356,25167200,25264157,25284983,25381373,25481921,25590584]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w028 : Window := ⟨22891690,25840563,6,row028.1,row028.2,vals028,3026,3215,AtlasPacked.projected data26⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked028 : (fix028).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band028 : Interval 22891690 25840563 := by
  apply certified w028 early high geom26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked028
  have eq : (fix028).map LowResiduals.number = vals028 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row029 := decodeRows primes 0x45873205014b0a042a046d0142a02c40823000024904bc88885804e3028c13ec200a4e9c16802a396008b2180989488411f4e201048c281302641b888080943d5257960211b01062440480ebb485b89229362b083d862068bb941c15a02926cc000000000243a8d6cd0c617650facf50d99d25c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals029 : List Nat := [26236103,26285933,26602130,26626610,26962526,27192461,27614051,27656183,27758351,28288181,28323689,28710218,28772945,28796315,28840166]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w029 : Window := ⟨25840563,29155563,7,row029.1,row029.2,vals029,3215,3415,AtlasPacked.projected data27⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked029 : (fix029).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band029 : Interval 25840563 29155563 := by
  apply certified w029 early high geom27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked029
  have eq : (fix029).map LowResiduals.number = vals029 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row030 := decodeRows primes 0x1000800010000000002080000582220040430204a8140021c2a02c45ca308c7a4910b88888580463028c072c20084e181e8022194808b208098b588433f4e329249c281302640b8880c0109e4a04930611901068400480ebb4a498d239362b083d86202822949c15a839b6cd597084326001a8f6c80c016650facf50c99d25c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals030 : List Nat := [29205017,29312300,29352920,29634734,30044570,30829277,31018466,31257665,31478072,32070209,32261045,32349887,32442947,32563046,32811014]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w030 : Window := ⟨29155563,32905960,7,row030.1,row030.2,vals030,3415,3628,AtlasPacked.projected data28⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked030 : (fix030).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band030 : Interval 29155563 32905960 := by
  apply certified w030 early high geom28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked030
  have eq : (fix030).map LowResiduals.number = vals030 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row031 := decodeRows primes 0x4000400000000c000200000000004201080000010000000100100180003080000000208000210432004c620204aa12240142a02c458232044a4910b888885804e20288072c200a4e9c1e802a197808b238098b588433f58329209c281302740b8880c102b24a249706119410ea4c0480ebb485baf2b836290035d620e87b949c15a83926cd59788432604188f6dc0c417600000350c99d05c3562de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals031 : List Nat := [32952488,33361844,33367241,33458708,34076345,34092959,34686416,34863293,34962419,35394959,35409020,35412002,35506028,35724908,36341447,36349598,36980261]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w031 : Window := ⟨32905960,37133290,7,row031.1,row031.2,vals031,3628,3854,AtlasPacked.projected data29⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked031 : (fix031).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band031 : Interval 32905960 37133290 := by
  apply certified w031 early high geom29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked031
  have eq : (fix031).map LowResiduals.number = vals031 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row032 := decodeRows primes 0x10000040000008000000080000000c00000400000000c0000000020000080001a000000000000002634002400000010c00020000000002520188000001004000010010058001708000000024800025862000090300008214010142800c454032006a4014bc88084800e02088072c200a4e9c5e802a395808b030080858c4b3f480203198280302701b8882c002b752249f06119010ea4c04c0ebb485baf2b936290835d620e8db949c018029a28c19708072204308f6dd0c4176507acb50c99d05c3562de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals032 : List Nat := [37355636,37884311,38182406,38705684,38961695,39229781,39460199,39569528,39599075,39662996,39961490,40581935,40641389,40716686]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w032 : Window := ⟨37133290,41902090,7,row032.1,row032.2,vals032,3854,4094,AtlasPacked.projected data30⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked032 : (fix032).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band032 : Interval 37133290 41902090 := by
  apply certified w032 early high geom30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked032
  have eq : (fix032).map LowResiduals.number = vals032 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row033 := decodeRows primes 0x2c00001400000000c00000002200000000000000000000000000034002400000210c0402000000400252018801000105400001201045800170800000042480026586220049630200aa14218146a00c454832006a4014bc88885a04e2228807ac00084a8012802a286008a010080a48c011f181281498280302741b8882c092bf52259f06119110ea4c0000cb94a5b292b936290835c0000000000401a021228d49788452600000001d0c4176107acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals033 : List Nat := [41929946]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w033 : Window := ⟨41902090,41943040,1,row033.1,row033.2,vals033,4094,4349,AtlasPacked.projected data31⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked033 : (fix033).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band033 : Interval 41902090 41943040 := by
  apply certified w033 early high geom31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked033
  have eq : (fix033).map LowResiduals.number = vals033 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row034 := decodeRows primes 0x2c00001400000000c00000002200000000000000000000000000034002400000210c0402000000400252018801000105400001201045800170800000042480026586220049630200aa14218146a00c454832006a4014bc88885a04e2228807ac00084a8012802a286008a010080a48c011f181281498280302741b8882c092bf52259f06119110ea4c0000cb94a5b292b936290835d620e8fb949c01a021228d497884526243a8f6dd0c4176107acf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals034 : List Nat := [42681719,42913139,43265315,43351019,43473341,43815560,43854575,43912556,44256728,44298224,44471975,44953736,45205760,46014953,46110356,46482032,46703123]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w034 : Window := ⟨41943040,47284503,7,row034.1,row034.2,vals034,4094,4349,AtlasPacked.projected data31⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked034 : (fix034).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band034 : Interval 41943040 47284503 := by
  apply certified w034 early high geom31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked034
  have eq : (fix034).map LowResiduals.number = vals034 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row035 := decodeRows primes 0x10800040080028000000890050012c00021400000040c0000000620401080141a000000000008412600000000000001000000000800002521188010001114002092010c5808170c00004842488126586220009030200861c2181c6a02c45ca32046a49348c18885a04a3a20c078c00084a8016c02a397008a210080a48c01bf5a328359c2813827c1b888ec092bf52379f06118500ca4c0480c914a5b29221040808059620e8fb949c05a039a68d490804622243a8f6dd0c4172001acf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals035 : List Nat := [47372804,47434802,48739532,48828470,49014443,49230323,49236206,50124695,50403944,51052403,51321254,51409760,51834494,52104314,53041739,53046758]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w035 : Window := ⟨47284503,53361000,7,row035.1,row035.2,vals035,4349,4620,AtlasPacked.projected data32⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked035 : (fix035).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band035 : Interval 47284503 53361000 := by
  apply certified w035 early high geom32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked035
  have eq : (fix035).map LowResiduals.number = vals035 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row036 := decodeRows primes 0x10800040082028000002c94450112c00821400000240c00004007204012c0141a00020008100845a6b4002600050a11d04020901a04002561188010101114502492030c5c8c1708000008c24801265866200496b0204ee1c218040a02c44822084100900080888180423020c136c00084a8416420a396808a231080a58ec3bf4a129359c2813827c1308044094a74024970610150242480c80cb14a5b2f2a1140908059620e8fb949c0100388241492804726243a8f6dd04417400000350c99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals036 : List Nat := [53448722,53527736,54646919,54994574,55091633,56047010,58465391,58553465,58757009,58852544,59104736,59136296]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w036 : Window := ⟨53361000,60221160,8,row036.1,row036.2,vals036,4620,4908,AtlasPacked.projected data33⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked036 : (fix036).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band036 : Interval 53361000 60221160 := by
  apply certified w036 early high geom33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked036
  have eq : (fix036).map LowResiduals.number = vals036 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row037 := decodeRows primes 0x112e00821400800240c0001404728c012c0141a0000800850084527b5102601850a11d04220901a0400256318801018111458249a130cdc8c170c140148c2488162104320040620204a800242046a02c448a288c5009100808981804a3028c13eca00a6a8456c22a397808a2304a8b48ecbbf4a129359c201aa27c1308064094a750659f06103512ca4804000394249852b11409080d9620e8fb949c018038a2c9495004626243a8f6c0000000107acf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals037 : List Nat := [61137260,62037986,62331671,62481977,62986688,64179593,64282256,64529657,66271805,66493619,66628880,67760339]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w037 : Window := ⟨60221160,67964490,8,row037.1,row037.2,vals037,4908,5214,AtlasPacked.projected data34⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked037 : (fix037).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band037 : Interval 60221160 67964490 := by
  apply certified w037 early high geom34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked037
  have eq : (fix037).map LowResiduals.number = vals037 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row038 := decodeRows primes 0x1000020000002220000000080b5102e008c0a30f0422090124600256318881018111458ac9a530cfc8c171c140149c64a816210432014c620204ae022ca0c0a02c44c3208c5049141c18985a04f3028c13eca00a6e8456c27a3970080000000148008015c129351c2802a0601b8806c196a758779f06103512ea48040043942498c21834020025d620e8fb949c058038b2414978047a6243a8f6dc0461765048cf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals038 : List Nat := [69650723,70177418,70339769,70367426,72627476,73197416,73780859,74403926,74671655,74705342,75876617,76385633]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w038 : Window := ⟨67964490,76701303,8,row038.1,row038.2,vals038,5214,5539,AtlasPacked.projected data35⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked038 : (fix038).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band038 : Interval 67964490 76701303 := by
  apply certified w038 early high geom35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked038
  have eq : (fix038).map LowResiduals.number = vals038 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row039 := decodeRows primes 0x851808042882038301802c9d45200000000000000000000000000008d512e4349a018aa208508c45a7b5112e018d1a31f442b2901a4400016200c8900200610a24105104a8801744100049900089e230432004c620204ea1a2421c6a02c4ccb208c7049149c58985a04f3828c33ec800a200414c07828500882384a8348a0a134c129351c2802a06c0a8802c1148408071a041000122a08000000000000023834020025d620e8fb949c05a038b2cd4978807a6243a8f6d50441045008cb50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals039 : List Nat := [78133247,78381110,78418079,78869789,79538357,79960604,80042114,81494045,81979523,85208888,85622084,86535188]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w039 : Window := ⟨76701303,86583063,8,row039.1,row039.2,vals039,5539,5885,AtlasPacked.projected data36⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked039 : (fix039).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band039 : Interval 76701303 86583063 := by
  apply certified w039 early high geom36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked039
  have eq : (fix039).map LowResiduals.number = vals039 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row040 := decodeRows primes 0x411800680a83e148800090408001292285180a142e8a138b81802c9dc52410844000000000000820100004b495020020800022a200180441a720112a03051211fc003080880301016300cc900601610a24905104e0881714100041810089e638572054c6a2204ee1e6da1c6a02c4dcb788c78691418d0904a00228a0001ec800a22045cc07829700882384a8358a0a36000000000000000000a8802c1948418071b061000122a0804c062a421a002b834020835d620e8fb949c15a839b6cd586800526243a8f6d50c41045058cf50c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals040 : List Nat := [87556367,88809341,89263316,89706116,90086369,91359992,92301338,93669845,94849016,96236051,96451364,97187492]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w040 : Window := ⟨86583063,97718760,8,row040.1,row040.2,vals040,5885,6252,AtlasPacked.projected data37⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked040 : (fix040).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band040 : Interval 86583063 97718760 := by
  apply certified w040 early high geom37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked040
  have eq : (fix040).map LowResiduals.number = vals040 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row041 := decodeRows primes 0x431809680a8be96880019044a841a92801000214084a330a80882405840610a06830882800211820300005b095004024840022a200180c61a7b0110a01050271bc41b280882100236310d8900601614a2410510cec889754940149910889f638772054c6b2204ee1e6da086a004418af88420490418d0905a04728a0403eca00a2a9c5cc37a39700892394b8358e8bb7103081510281280401a8882c194841a171b061011122a080c406ab421a042b83403083dd620e8fb949c15a83932cc000000000243a8f6c000000000000350d99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals041 : List Nat := [98706935,99288341,100355615,101455727,105193142,105343796,105439262,106797014,108232889,108391685,109577555,110006753]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w041 : Window := ⟨97718760,110290410,8,row041.1,row041.2,vals041,6252,6642,AtlasPacked.projected data38⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked041 : (fix041).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band041 : Interval 97718760 110290410 := by
  apply certified w041 early high geom38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked041
  have eq : (fix041).map LowResiduals.number = vals041 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row042 := decodeRows primes 0x431a49680a8be96880099044a841a96c8100021408883b1a80803405840610b0683188a80021182030004db0950060248c0122a208180c61afb1110a01850a71fc53b280986b00276310d8900e01614a25185104fc8c975c940149950889e60851205084200042c140da086a0044189f88420493418d8985a04f2aa0413ec000a2a1848027a2930008021090050ec1275630815942812a0481888800094351216890010b51288040cc06ab421a842b8360b083dd620e8fb949c15a039368c000000000243a8f6dd0c612600000350c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals042 : List Nat := [110591561,116420027,116564432,117268643,117291158,118683680,118701998,118717310,119648912,121604381,121873244,124026857]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w042 : Window := ⟨110290410,124503123,9,row042.1,row042.2,vals042,6642,7057,AtlasPacked.projected data39⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked042 : (fix042).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band042 : Interval 110290410 124503123 := by
  apply certified w042 early high geom39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked042
  have eq : (fix042).map LowResiduals.number = vals042 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row043 := decodeRows primes 0x420841400a8828408019804468000208810002142a883b5ac0803405850690f068318ca800a1982030004db4950064248e01b2a208180c61afb0110e01851231fc53b880886301276310dc901e11e55aa5987104fc8e975c940149d54889f608512050c6220042c144da086a02441cbfa8472693088c0081000b2a80400c8200a28105002623930008221098150ec12f5e3091590281282400b808a81901158768b0010a510a8440cc0eab421aac088120a0825d620e8fb949800000000010168805a2243a8f6d80c612600000350c99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals043 : List Nat := [125652602,127517906,127818749,128140724,128220332,129161636,129808157,134738588,134803226,135212534,136169393,138264059]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w043 : Window := ⟨124503123,140550010,9,row043.1,row043.2,vals043,7057,7498,AtlasPacked.projected data40⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked043 : (fix043).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band043 : Interval 124503123 140550010 := by
  apply certified w043 early high geom40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked043
  have eq : (fix043).map LowResiduals.number = vals043 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row044 := decodeRows primes 0x620c41480a892840821980446800020a81000a142a883bdac1883405850690f46831cda888a19c2031224df4951264249e05b2a20858cce5efb0110e03851a71fc53b890886601224200c4101011c10085927108e808064c940149954089d608552050c622004ec1c4d8080a00400434a8418203098c0081800b2a88400c8200a2818528262393000a229098158ec12e5220014042000a2180b800a00909158668b0010b510a84004c0eab4a1b89088120a0835d620e8fb949c15a83936cd1148805a2243a8f6d90c616600000350c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals044 : List Nat := [140994164,142349525,142627172,142807121,143940494,146990447,149213018,149516405,151505672,154323032,154459574,157562480]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w044 : Window := ⟨140550010,158642890,9,row044.1,row044.2,vals044,7498,7966,AtlasPacked.projected data41⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked044 : (fix044).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band044 : Interval 140550010 158642890 := by
  apply certified w044 early high geom41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked044
  have eq : (fix044).map LowResiduals.number = vals044 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row045 := decodeRows primes 0x630c49480a89284082198044680003ae85080a142ac83bdac1883c2585260020000041000000000011000054901200041001a2a60008c8c44ea11128038510104818b810980f01224218c4101811e1008592630cf88a965c940109974a89d4005520404602004c208410180a00440435a841a203098c8085800f2a88c00c0a00a0e181ac3623158003211498010e899452300148c200ba2180b808a8194935a669b0211b510a84008c0e204a0825088160b0835d620e8fb949c10801936091968807a2243a8f6dd0c616600000350c99d05c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals045 : List Nat := [158748677,159927584,160071833,160327550,160610189,161093861,161205875,161315303,162490529,162942257,165041567,166289408]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w045 : Window := ⟨158642890,167772160,8,row045.1,row045.2,vals045,7966,8463,AtlasPacked.projected data42⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked045 : (fix045).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band045 : Interval 158642890 167772160 := by
  apply certified w045 early high geom42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked045
  have eq : (fix045).map LowResiduals.number = vals045 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem full : Interval 1000001 167772160 :=
  (join (join (join (join (join band000 band001) (join band002 (join band003 band004))) (join (join band005 (join band006 band007)) (join band008 (join band009 band010)))) (join (join (join band011 (join band012 band013)) (join band014 (join band015 band016))) (join (join band017 (join band018 band019)) (join band020 (join band021 band022))))) (join (join (join (join band023 band024) (join band025 (join band026 band027))) (join (join band028 (join band029 band030)) (join band031 (join band032 band033)))) (join (join (join band034 (join band035 band036)) (join band037 (join band038 band039))) (join (join band040 (join band041 band042)) (join band043 (join band044 band045))))))

end HeptagonalAnnulus.CompactRange.Piece2

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1_H2_R1.H2 := by
  intro n hl hu
  exact HeptagonalAnnulus.two_le_ncard (HeptagonalAnnulus.CompactRange.Piece2.full n (by omega) (by omega))
