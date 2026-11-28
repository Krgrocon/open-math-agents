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
private theorem rowSingle11_00 : PrimeRange 11 16384 16896 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=18) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_01 : PrimeRange 11 16896 17408 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=18) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_02 : PrimeRange 11 17408 17664 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=18) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_03 : PrimeRange 11 17664 17920 :=
  PrimeRange.of_band (A:=6) (F:=2) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=4) (b:=2) (fuel:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_04 : PrimeRange 11 17920 18432 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=18) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_05 : PrimeRange 11 18432 20480 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=10) (b:=2) (fuel:=90) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_06 : PrimeRange 11 20480 21504 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=18) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_07 : PrimeRange 11 21504 22016 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=18) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_08 : PrimeRange 11 22016 22528 :=
  PrimeRange.of_band (A:=4) (F:=3) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=2) (b:=3) (fuel:=3) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_09 : PrimeRange 11 22528 24576 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=44) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_10 : PrimeRange 11 24576 26624 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=9) (b:=3) (fuel:=162) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_11 : PrimeRange 11 26624 27136 :=
  PrimeRange.of_band (A:=7) (F:=4) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=5) (b:=4) (fuel:=48) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_12 : PrimeRange 11 27136 27648 :=
  PrimeRange.of_band (A:=7) (F:=4) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=5) (b:=4) (fuel:=48) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_13 : PrimeRange 11 27648 28672 :=
  PrimeRange.of_band (A:=7) (F:=4) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=5) (b:=4) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle11_14 : PrimeRange 11 28672 32768 :=
  PrimeRange.of_band (A:=9) (F:=4) (by decide)
    (bankCheck_sound (p:=11) (u:=2) (v:=0) (a:=7) (b:=4) (fuel:=170) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle11 : PrimeRange 11 16384 32768 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle11_00 (PrimeRange.join rowSingle11_01 rowSingle11_02)) (PrimeRange.join (PrimeRange.join rowSingle11_03 rowSingle11_04) (PrimeRange.join rowSingle11_05 rowSingle11_06))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle11_07 rowSingle11_08) (PrimeRange.join rowSingle11_09 rowSingle11_10)) (PrimeRange.join (PrimeRange.join rowSingle11_11 rowSingle11_12) (PrimeRange.join rowSingle11_13 rowSingle11_14))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle11 {n : ℕ} {w : ℤ} (sq : (11:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 671088640 ≤ n) : TwoPractical n :=
  prime_octave (B:=16384) (by decide) rangesSingle11 ⟨10,(-9),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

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
private theorem rowSingle17_00 : PrimeRange 17 8192 9216 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=9) (b:=3) (fuel:=678) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_01 : PrimeRange 17 9216 9728 :=
  PrimeRange.of_band (A:=11) (F:=1) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=9) (b:=1) (fuel:=30) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_02 : PrimeRange 17 9728 10240 :=
  PrimeRange.of_band (A:=7) (F:=4) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=5) (b:=4) (fuel:=194) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_03 : PrimeRange 17 10240 11264 :=
  PrimeRange.of_band (A:=7) (F:=4) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=5) (b:=4) (fuel:=182) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_04 : PrimeRange 17 11264 12288 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=30) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_05 : PrimeRange 17 12288 13312 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_06 : PrimeRange 17 13312 14336 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=50) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle17_07 : PrimeRange 17 14336 16384 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=17) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=60) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle17 : PrimeRange 17 8192 16384 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle17_00 rowSingle17_01) (PrimeRange.join rowSingle17_02 rowSingle17_03)) (PrimeRange.join (PrimeRange.join rowSingle17_04 rowSingle17_05) (PrimeRange.join rowSingle17_06 rowSingle17_07)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle17 {n : ℕ} {w : ℤ} (sq : (17:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 167772160 ≤ n) : TwoPractical n :=
  prime_octave (B:=8192) (by decide) rangesSingle17 ⟨12,(-7),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_00 : PrimeRange 19 8192 9216 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_01 : PrimeRange 19 9216 9728 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=48) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_02 : PrimeRange 19 9728 10240 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=9) (b:=3) (fuel:=658) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_03 : PrimeRange 19 10240 10496 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_04 : PrimeRange 19 10496 10624 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_05 : PrimeRange 19 10624 10752 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=156) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_06 : PrimeRange 19 10752 10816 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=156) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_07 : PrimeRange 19 10816 10880 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=154) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_08 : PrimeRange 19 10880 10912 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=154) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_09 : PrimeRange 19 10912 10944 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=152) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_10 : PrimeRange 19 10944 10976 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=152) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_11 : PrimeRange 19 10976 10992 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=152) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_12 : PrimeRange 19 10992 11008 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=152) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_13 : PrimeRange 19 11008 11264 :=
  PrimeRange.of_band (A:=7) (F:=4) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=4) (fuel:=188) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_14 : PrimeRange 19 11264 11776 :=
  PrimeRange.of_band (A:=7) (F:=5) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=5) (fuel:=866) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_15 : PrimeRange 19 11776 12288 :=
  PrimeRange.of_band (A:=7) (F:=5) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=5) (b:=5) (fuel:=860) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_16 : PrimeRange 19 12288 14336 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=60) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_17 : PrimeRange 19 14336 15360 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=50) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle19_18 : PrimeRange 19 15360 16384 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=19) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle19 : PrimeRange 19 8192 16384 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle19_00 rowSingle19_01) (PrimeRange.join rowSingle19_02 rowSingle19_03)) (PrimeRange.join (PrimeRange.join rowSingle19_04 rowSingle19_05) (PrimeRange.join rowSingle19_06 (PrimeRange.join rowSingle19_07 rowSingle19_08)))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle19_09 rowSingle19_10) (PrimeRange.join rowSingle19_11 (PrimeRange.join rowSingle19_12 rowSingle19_13))) (PrimeRange.join (PrimeRange.join rowSingle19_14 rowSingle19_15) (PrimeRange.join rowSingle19_16 (PrimeRange.join rowSingle19_17 rowSingle19_18)))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle19 {n : ℕ} {w : ℤ} (sq : (19:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 167772160 ≤ n) : TwoPractical n :=
  prime_octave (B:=8192) (by decide) rangesSingle19 ⟨2,(-1),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_00 : PrimeRange 23 8192 9216 :=
  PrimeRange.of_band (A:=7) (F:=3) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=5) (b:=3) (fuel:=66) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_01 : PrimeRange 23 9216 9728 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_02 : PrimeRange 23 9728 10240 :=
  PrimeRange.of_band (A:=9) (F:=2) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=7) (b:=2) (fuel:=44) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_03 : PrimeRange 23 10240 10752 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=188) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_04 : PrimeRange 23 10752 11264 :=
  PrimeRange.of_band (A:=7) (F:=5) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=5) (b:=5) (fuel:=1102) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_05 : PrimeRange 23 11264 11776 :=
  PrimeRange.of_band (A:=7) (F:=5) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=5) (b:=5) (fuel:=1064) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_06 : PrimeRange 23 11776 12288 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=172) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_07 : PrimeRange 23 12288 14336 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=70) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle23_08 : PrimeRange 23 14336 16384 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=23) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=268) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle23 : PrimeRange 23 8192 16384 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle23_00 rowSingle23_01) (PrimeRange.join rowSingle23_02 rowSingle23_03)) (PrimeRange.join (PrimeRange.join rowSingle23_04 rowSingle23_05) (PrimeRange.join rowSingle23_06 (PrimeRange.join rowSingle23_07 rowSingle23_08))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle23 {n : ℕ} {w : ℤ} (sq : (23:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 167772160 ≤ n) : TwoPractical n :=
  prime_octave (B:=8192) (by decide) rangesSingle23 ⟨7,(-3),by decide⟩ sq (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_00 : PrimeRange 29 16384 18432 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=302) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_01 : PrimeRange 29 18432 19456 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=266) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_02 : PrimeRange 29 19456 20480 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_03 : PrimeRange 29 20480 22528 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=4) (fuel:=310) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_04 : PrimeRange 29 22528 24576 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=4) (fuel:=280) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_05 : PrimeRange 29 24576 26624 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_06 : PrimeRange 29 26624 27648 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=54) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_07 : PrimeRange 29 27648 28160 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_08 : PrimeRange 29 28160 28416 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=48) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_09 : PrimeRange 29 28416 28672 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_10 : PrimeRange 29 28672 28800 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_11 : PrimeRange 29 28800 28928 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_12 : PrimeRange 29 28928 28992 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=50) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_13 : PrimeRange 29 28992 29056 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=50) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_14 : PrimeRange 29 29056 29184 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=46) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_15 : PrimeRange 29 29184 29696 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=184) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_16 : PrimeRange 29 29696 30208 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=9) (b:=3) (fuel:=330) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_17 : PrimeRange 29 30208 30720 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=174) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_18 : PrimeRange 29 30720 30976 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=174) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_19 : PrimeRange 29 30976 31232 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=44) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_20 : PrimeRange 29 31232 31744 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=44) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle29_21 : PrimeRange 29 31744 32768 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=29) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle29 : PrimeRange 29 16384 32768 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle29_00 rowSingle29_01) (PrimeRange.join rowSingle29_02 (PrimeRange.join rowSingle29_03 rowSingle29_04))) (PrimeRange.join (PrimeRange.join rowSingle29_05 (PrimeRange.join rowSingle29_06 rowSingle29_07)) (PrimeRange.join rowSingle29_08 (PrimeRange.join rowSingle29_09 rowSingle29_10)))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle29_11 rowSingle29_12) (PrimeRange.join rowSingle29_13 (PrimeRange.join rowSingle29_14 rowSingle29_15))) (PrimeRange.join (PrimeRange.join rowSingle29_16 (PrimeRange.join rowSingle29_17 rowSingle29_18)) (PrimeRange.join rowSingle29_19 (PrimeRange.join rowSingle29_20 rowSingle29_21)))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle29 {n : ℕ} {w : ℤ} (sq : (29:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 671088640 ≤ n) : TwoPractical n :=
  prime_octave (B:=16384) (by decide) rangesSingle29 ⟨3,(-1),by decide⟩ sq (by omega)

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
private theorem rowSingle31_00 : PrimeRange 31 16384 16448 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=72) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_01 : PrimeRange 31 16448 16512 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=72) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_02 : PrimeRange 31 16512 16640 :=
  PrimeRange.of_band (A:=12) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=10) (b:=2) (fuel:=262) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_03 : PrimeRange 31 16640 16704 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=72) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_04 : PrimeRange 31 16704 16768 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=70) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_05 : PrimeRange 31 16768 16896 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=70) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_06 : PrimeRange 31 16896 17408 :=
  PrimeRange.of_band (A:=9) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=7) (b:=3) (fuel:=178) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_07 : PrimeRange 31 17408 18432 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=298) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_08 : PrimeRange 31 18432 18944 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=280) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_09 : PrimeRange 31 18944 19456 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=268) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_10 : PrimeRange 31 19456 19712 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=266) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_11 : PrimeRange 31 19712 19968 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=6) (b:=4) (fuel:=354) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_12 : PrimeRange 31 19968 20480 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=58) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_13 : PrimeRange 31 20480 20992 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=58) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_14 : PrimeRange 31 20992 21504 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_15 : PrimeRange 31 21504 22528 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_16 : PrimeRange 31 22528 23040 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=54) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_17 : PrimeRange 31 23040 23552 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_18 : PrimeRange 31 23552 23808 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_19 : PrimeRange 31 23808 24064 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=52) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_20 : PrimeRange 31 24064 24320 :=
  PrimeRange.of_band (A:=5) (F:=5) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=3) (b:=5) (fuel:=206) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_21 : PrimeRange 31 24320 24576 :=
  PrimeRange.of_band (A:=5) (F:=5) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=3) (b:=5) (fuel:=206) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_22 : PrimeRange 31 24576 24832 :=
  PrimeRange.of_band (A:=5) (F:=5) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=3) (b:=5) (fuel:=206) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_23 : PrimeRange 31 24832 25088 :=
  PrimeRange.of_band (A:=6) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=4) (b:=3) (fuel:=20) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_24 : PrimeRange 31 25088 25600 :=
  PrimeRange.of_band (A:=10) (F:=2) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=2) (fuel:=50) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_25 : PrimeRange 31 25600 26624 :=
  PrimeRange.of_band (A:=10) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=8) (b:=3) (fuel:=210) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_26 : PrimeRange 31 26624 28672 :=
  PrimeRange.of_band (A:=8) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=6) (b:=3) (fuel:=56) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_27 : PrimeRange 31 28672 30720 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=9) (b:=3) (fuel:=364) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_28 : PrimeRange 31 30720 31744 :=
  PrimeRange.of_band (A:=11) (F:=3) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=9) (b:=3) (fuel:=336) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowSingle31_29 : PrimeRange 31 31744 32768 :=
  PrimeRange.of_band (A:=8) (F:=4) (by decide)
    (bankCheck_sound (p:=31) (u:=2) (v:=0) (a:=6) (b:=4) (fuel:=214) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesSingle31 : PrimeRange 31 16384 32768 :=
  (PrimeRange.join (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle31_00 (PrimeRange.join rowSingle31_01 rowSingle31_02)) (PrimeRange.join (PrimeRange.join rowSingle31_03 rowSingle31_04) (PrimeRange.join rowSingle31_05 rowSingle31_06))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle31_07 rowSingle31_08) (PrimeRange.join rowSingle31_09 rowSingle31_10)) (PrimeRange.join (PrimeRange.join rowSingle31_11 rowSingle31_12) (PrimeRange.join rowSingle31_13 rowSingle31_14)))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle31_15 (PrimeRange.join rowSingle31_16 rowSingle31_17)) (PrimeRange.join (PrimeRange.join rowSingle31_18 rowSingle31_19) (PrimeRange.join rowSingle31_20 rowSingle31_21))) (PrimeRange.join (PrimeRange.join (PrimeRange.join rowSingle31_22 rowSingle31_23) (PrimeRange.join rowSingle31_24 rowSingle31_25)) (PrimeRange.join (PrimeRange.join rowSingle31_26 rowSingle31_27) (PrimeRange.join rowSingle31_28 rowSingle31_29)))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlySingle31 {n : ℕ} {w : ℤ} (sq : (31:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (hn : 671088640 ≤ n) : TwoPractical n :=
  prime_octave (B:=16384) (by decide) rangesSingle31 ⟨28,(-9),by decide⟩ sq (by omega)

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
private def banksrowPaired29_00 : List PhaseBank := [⟨2,0,4,1,5,3,250034652⟩,⟨2,0,2,2,3,14,286261794⟩,⟨2,0,5,3,93,25,574464⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_00 : PairedRange 29 8192 9216 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_01 : List PhaseBank := [⟨2,0,2,2,3,14,358087338⟩,⟨2,0,5,1,11,16,2622720⟩,⟨2,0,2,3,11,26,41943120⟩,⟨2,0,7,2,63,24,134217732⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_01 : PairedRange 29 9216 10240 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_02 : List PhaseBank := [⟨2,0,2,2,3,14,360710058⟩,⟨2,0,0,3,3,17,41943120⟩,⟨2,0,7,0,3,20,134217732⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_02 : PairedRange 29 10240 11264 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_03 : List PhaseBank := [⟨2,0,0,3,3,17,380971866⟩,⟨2,0,7,0,3,20,151179300⟩,⟨2,0,5,1,3,16,525312⟩,⟨2,0,5,3,63,25,4194432⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_03 : PairedRange 29 11264 12288 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_04 : List PhaseBank := [⟨2,0,0,3,3,17,515238750⟩,⟨2,0,7,0,3,20,16912416⟩,⟨2,0,3,2,9,7,4719744⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_04 : PairedRange 29 12288 13312 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_05 : List PhaseBank := [⟨2,0,5,1,3,16,346690890⟩,⟨2,0,1,3,7,23,139461252⟩,⟨2,0,5,2,19,9,17090592⟩,⟨2,0,8,0,11,10,33554448⟩,⟨2,0,8,2,97,12,73728⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_05 : PairedRange 29 13312 14336 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_06 : List PhaseBank := [⟨2,0,5,1,3,16,363517290⟩,⟨2,0,1,3,11,23,138412164⟩,⟨2,0,5,2,15,9,264192⟩,⟨2,0,8,2,89,12,33628176⟩,⟨2,0,5,3,51,25,1049088⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_06 : PairedRange 29 14336 15360 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired29_07 : List PhaseBank := [⟨2,0,5,1,3,16,397071738⟩,⟨2,0,1,3,5,23,138485892⟩,⟨2,0,3,2,3,7,264192⟩,⟨2,0,5,3,53,25,1049088⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired29_07 : PairedRange 29 15360 16384 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired29_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired29 : PairedRange 29 8192 16384 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired29_00 rowPaired29_01) (PairedRange.join rowPaired29_02 rowPaired29_03)) (PairedRange.join (PairedRange.join rowPaired29_04 rowPaired29_05) (PairedRange.join rowPaired29_06 rowPaired29_07)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired29 {n : ℕ} {w : ℤ} (sq : (29:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(29:ℤ) ∣ w) (hn : 167772160 ≤ n) : TwoPractical n :=
  paired_octave (B:=8192) (by decide) rangesPaired29 ⟨3,(-1),by decide⟩ sq nz (by omega)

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
private def banksrowPaired53_00 : List PhaseBank := [⟨2,0,2,2,3,17,7710408734558646⟩,⟨2,0,0,3,3,3,26388581058048⟩,⟨2,0,7,0,7,5,141149805314112⟩,⟨2,0,5,1,15,4,53692071936⟩,⟨2,0,2,3,11,14,1099511635968⟩,⟨2,0,4,2,17,44,2199023259648⟩,⟨2,0,7,2,85,32,1125899906842632⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_00 : PairedRange 53 16384 17408 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_01 : List PhaseBank := [⟨2,0,2,2,3,17,7719514065522102⟩,⟨2,0,5,1,12,4,1284386352333384⟩,⟨2,0,2,3,11,14,1099813625856⟩,⟨2,0,4,2,13,44,2199023259648⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_01 : PairedRange 53 17408 17920 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_02 : List PhaseBank := [⟨2,0,2,2,3,17,7720613577158070⟩,⟨2,0,7,1,25,1,1284386654323272⟩,⟨2,0,6,3,151,34,2199023259648⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_02 : PairedRange 53 17920 18432 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_03 : List PhaseBank := [⟨2,0,2,2,3,17,7722950039436726⟩,⟨2,0,0,3,3,3,158329976390208⟩,⟨2,0,7,1,17,1,1125917087236104⟩,⟨2,0,5,3,77,15,2151677952⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_03 : PairedRange 53 18432 20480 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_04 : List PhaseBank := [⟨2,0,0,3,3,3,561854732582880⟩,⟨2,0,7,0,3,5,1689915012661272⟩,⟨2,0,3,2,11,35,6755420918513670⟩,⟨2,0,5,1,7,4,8590983168⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_04 : PairedRange 53 20480 21504 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_05 : List PhaseBank := [⟨2,0,0,3,3,3,1125358738898928⟩,⟨2,0,7,0,3,5,1126415303409672⟩,⟨2,0,3,2,12,35,6755425212432390⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_05 : PairedRange 53 21504 22528 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_06 : List PhaseBank := [⟨2,0,0,3,3,3,2251533523681272⟩,⟨2,0,5,1,3,4,60131377152⟩,⟨2,0,3,2,9,35,6755536880074758⟩,⟨2,0,5,2,23,22,68719607808⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_06 : PairedRange 53 22528 24576 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_07 : List PhaseBank := [⟨2,0,5,1,3,4,1108443020526576⟩,⟨2,0,3,2,9,35,10033345668096⟩,⟨2,0,1,3,11,28,1126449662672904⟩,⟨2,0,8,0,11,29,2200105390080⟩,⟨2,0,6,3,115,34,6760072566835206⟩,⟨2,0,8,2,121,16,553648128⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_07 : PairedRange 53 24576 26624 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_08 : List PhaseBank := [⟨2,0,5,1,3,4,2243140102522872⟩,⟨2,0,3,3,15,7,4511984460593154⟩,⟨2,0,6,3,93,34,2252074691624964⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_08 : PairedRange 53 26624 28672 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired53_09 : List PhaseBank := [⟨2,0,5,1,3,4,2247676141703160⟩,⟨2,0,3,2,3,35,4504699440996354⟩,⟨2,0,8,0,5,29,2199023259648⟩,⟨2,0,7,3,201,17,2252074892951556⟩,⟨2,0,8,2,81,16,549755830272⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired53_09 : PairedRange 53 28672 32768 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired53_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired53 : PairedRange 53 16384 32768 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired53_00 rowPaired53_01) (PairedRange.join rowPaired53_02 (PairedRange.join rowPaired53_03 rowPaired53_04))) (PairedRange.join (PairedRange.join rowPaired53_05 rowPaired53_06) (PairedRange.join rowPaired53_07 (PairedRange.join rowPaired53_08 rowPaired53_09))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired53 {n : ℕ} {w : ℤ} (sq : (53:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(53:ℤ) ∣ w) (hn : 671088640 ≤ n) : TwoPractical n :=
  paired_octave (B:=16384) (by decide) rangesPaired53 ⟨16,(-3),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.CompactRange.Piece3
open LowJoin PrimeFormal HeptagonalWheel.Packed


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good00 : PolicySound (671088640,11,0xb7) :=
  policy_of_table (paired:=false) (roots:=[3,4,1,0,2,0,0,5,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle11 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good01 : PolicySound (41943040,13,0x1bb) :=
  policy_of_table (paired:=false) (roots:=[3,6,0,5,0,1,0,4,2,0,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle13 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good02 : PolicySound (167772160,17,0x7497) :=
  policy_of_table (paired:=false) (roots:=[3,7,2,0,4,0,0,0,0,0,1,0,8,6,5,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle17 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good03 : PolicySound (167772160,19,0x6a1b3) :=
  policy_of_table (paired:=false) (roots:=[3,7,0,0,6,0,0,2,5,0,0,0,0,4,0,1,0,9,8]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle19 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good04 : PolicySound (167772160,23,0x143eb3) :=
  policy_of_table (paired:=false) (roots:=[3,7,0,0,10,5,0,6,0,1,8,9,11,0,0,0,0,0,4,0,2,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle23 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good05 : PolicySound (671088640,29,0xe86b0bb) :=
  policy_of_table (paired:=false) (roots:=[3,7,0,10,13,8,0,12,0,0,0,0,5,6,0,0,0,14,2,0,0,0,0,1,0,9,11,4,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle29 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good06 : PolicySound (163840,3,0x3) :=
  policy_of_table (paired:=false) (roots:=[0,1,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle3 sq h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good07 : PolicySound (671088640,31,0x490ea3db) :=
  policy_of_table (paired:=false) (roots:=[3,7,0,6,13,0,1,14,9,11,0,0,0,8,0,12,0,10,4,5,0,0,0,0,15,0,0,2,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq _ h => Low.earlySingle31 sq h)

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
private theorem good14 : PolicySound (167772160,29,0xe8630bb) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,10,13,8,0,12,0,0,0,0,5,6,0,0,0,14,2,0,0,0,0,1,0,9,11,4,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired29 sq (nz rfl) h)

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
private theorem good19 : PolicySound (671088640,53,0x66075da52dd7) :=
  policy_of_table (paired:=true) (roots:=[3,7,6,0,13,0,14,17,8,0,12,5,0,23,0,0,15,0,26,0,0,1,0,9,11,0,25,20,4,0,19,0,21,2,16,0,0,0,0,0,0,18,24,0,0,22,10,0,0,0,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired53 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def ruleset : List Policy := [(671088640,11,0xb7),(41943040,13,0x1bb),(167772160,17,0x7497),(167772160,19,0x6a1b3),(167772160,23,0x143eb3),(671088640,29,0xe86b0bb),(163840,3,0x3),(671088640,31,0x490ea3db),(10485760,7,0x53),(163840,11,0x97),(167772160,29,0xe8630bb),(41943040,31,0x90ea3db),(41943040,43,0x2c41d1f7293),(671088640,53,0x66075da52dd7)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem early : ∀ r ∈ ruleset, PolicySound r := (policy_cons good00 (policy_cons good01 (policy_cons good02 (policy_cons good03 (policy_cons good04 (policy_cons good05 (policy_cons good06 (policy_cons good07 (policy_cons good08 (policy_cons good09 (policy_cons good14 (policy_cons good16 (policy_cons good18 (policy_cons good19 policy_nil))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem high : safeRows [] := by intro r h; simp at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data42 : Nat := 0x7f07f83f81fc0fe7503247feef77bbddeef73d80324788003188000000c5c0d01dacccc666666666a20680eb673333999ccce600d01ce7e1f87e1f83e0a034072a88aa232cccb332accaa2228df0526dc0d02c2a4a5a525292dc0c29b33199ccce66260614d3f81ff01ff0140c299e3228c83208c23288d2300c98f050aa488d220883488224c8218150ab0326a3b208a308a208a2482500d0990326a1a4ac2b0a8a82a0a8e0342c00c9a7b76eddb322064cbba4b692d101a12d779ce7a6034257ad6b490030c54a88ab22a8a30728400c324aae4aaac502438e03440c0ca33b4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom42 : ∀ r ∈ AtlasPacked.projected data42, LocalSafe 7966 8463 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data43 : Nat := 0xfc3f8fe3f8fe140680e5d7afd7af5ebf6e0680e15a52d2d69696e0614d99dcce6773393030a69fc1ffc1ffc0a0614cf30c38e38e18064cc9112441146511449904301a156064d4764114611451165914a01a132064d435958565515054551c0685801934f515165459554555620684881934eed2db5b440684b5defbde980d095ea288a22cca541ca10030c9483fc08c0ca14ae
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom43 : ∀ r ∈ AtlasPacked.projected data43, LocalSafe 8463 8991 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data44 : Nat := 0x3739dce73b9ce72e0680ed67777777333bbd1034075bbbbdddceeef7300680e755554aaaa8555c0614e15adad6d696b6e0614d922110402014103266981fe003fe008064ccf79e38e38e18064cc95ad6b5ad6ac0c998ecaa28aa28a22cb22940342640c9a86b2aaacaa2aaa8aa380d0b003269eb8e38e39881a12ed14551651645945018644068535b649363c0c315e82a4a42c2c540ca10050c9487fe08c0ca14b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom44 : ∀ r ∈ AtlasPacked.projected data44, LocalSafe 8991 9552 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data45 : Nat := 0x700fe01fc03f0c00614e72aaaaaaa95555a018539755556aaaad55701853876b6b7b5bdadb81853658c663318cd040c99a60ffc00ffc02019333e55055255055055a152201a118064d49515651146511445954301a156064d4765514559455165554a01a132064d436733399c701a12f455055055054254240619881a14eefedbfb440684b5b6c9b63c0c315e2aaaa540ca153d0aaaaad0701d108080e8c0ca34af
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom45 : ∀ r ∈ AtlasPacked.projected data45, LocalSafe 9552 10149 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data46 : Nat := 0x780ff03fc07f8c00614e7eaaaaaabf5555a0185397d555faaabf5570185385cce63399cd040c99a700aaaaab0100aaaaaa4130342100c9a9ef3cf3efbe300c9992a2acaa2aca2a8ab2a860342ac0c9a8ed9364d93280684c31515152565616153c0618701a14f455055855a55155240619881a14edc639c6140618b5b6ddb63c0c315faaaaa540ca1531aaaaaab03c0d81c03448c0ca34ae
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom46 : ∀ r ∈ AtlasPacked.projected data46, LocalSafe 10149 10783 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data47 : Nat := 0x13333333337777a00614ebf83fe07fc1ff9800c29cffd55555ffeaab4030a728000ffffe0005f032670eaaaaaaaaaaac03266cbb9cee7339e0819334c7ffe07ffe040326678fc0fc0fc0c0684c714514145141659414c0186280685431515156565655153c0618701a14f455955955955155240619881a14edcf39ce140618b5666644300ca15eaab2222322640d115032894c2aaaaaaa1c03448c0ca24af
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom47 : ∀ r ∈ AtlasPacked.projected data47, LocalSafe 10783 11456 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data48 : Nat := 0x544446444464444445555911111158064db81855c5945145851451459451450514514e01934606156d9999bbbbbbbbbd0030a75c1870e1c3870c1e064ce78c318c718c71a90193394020080555555555554008022601a1be064d6155555111191111911119916a068560193566545515956541515654956806860819354e15555555429555555542606842019353fc0ff81fe2201a1324ff0fe0fe060342638aaaaaaa780c317a9b26d93240618bb666666300ca15eaaaaa23322640d115032894cccce700d114b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom48 : ∀ r ∈ AtlasPacked.projected data48, LocalSafe 11456 12172 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data49 : Nat := 0xccc88899999911c032676d6a5294a5294a6001933ad42550150054015a05421501541806847819359e39c639c639cea4064ce5808025555555555555502008980686f81935855555555554444664446645a81a158064d59f7bbdfef7fc1032669ccce666667260684cff83fe0ffc880684c93fc3fc7fc180d098ea8b2aa8a2aacb2aa98030c500d0a87eaaaaaa9e030c5eb6d9b66c901862ece3870e100650b5666eee300ca15ffffea540ca1530
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom49 : ∀ r ∈ AtlasPacked.projected data49, LocalSafe 12172 12932 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data50 : Nat := 0xcccc9999999991c032676d6b5ad6a5294a6001933af1e3c78e3c78f0f032673a82a0a82ad2a0a82a02b0a82a050343480c9acb0100aaaaaaaaaaaaaaaa4051300d0df0326b0aaaaaaaaaaaaaacc888cc8b50342b00c9ab34b4b4b6b6b680684d399dddcccee4c0d099eaaa42aaaab10aaaaacb00c3440342a4bff3ff3fe0c0684c75b496d2598030c61ffeaaaaa780c317a88230c932c9220a603284814327671e38f0803285a8a2b2a2a2b2a4c0d10c0328978ca328ca3288070e640d12530
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom50 : ∀ r ∈ AtlasPacked.projected data50, LocalSafe 12932 13740 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data51 : Nat := 0xa0b0a4b2a2a282c292828282cac20342700c9adb5ad6b5ad6b5ad80064ceb52954155055415585569540550601a11e064d6759541505595615055156950550a0686901935960295555555555555555550a2601a1be064d6152b5ad6b5a96a0684d9455945194511451145115981866806855359595951515152545455501862606854fad694a529580618c9666666666480c318eb6d2db5b300618c3529494a4c01942f6925a496980ca176f1e3cf0803285aaaab2a2a2b2a4c0d10c03289792896512ca261249403607c20a88030e640d14530
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom51 : ∀ r ∈ AtlasPacked.projected data51, LocalSafe 13740 14598 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data52 : Nat := 0x505951595151595149414545656101a138064d6d445194459146551565515455956f01a180064d6b565551550554155a5569551554601a11e064d6759545545595655455156554550a0686901935967319cc66339a601a13854651144511445114451156401866a06855965596559455945514551598186680685532aaa5554aaa80c319f5ad6b5ad2b00c3192ccccddddc9018631d0414925a596185055c0650c028650d4b5ad29300650bdb4b6d25a603285dcaac2ac2aa0aa910344200ca26aeca228ea3249f070e880d8130344d7b32c8b22c88030e3c0d824b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom52 : ∀ r ∈ AtlasPacked.projected data52, LocalSafe 14598 15510 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data53 : Nat := 0x6d6b7bdadef6b7ac032678aa2b2a2b2a2a2b2a2aaca8a8acac20342700c9adbdef7bdef7bdef80064ceb3c1e1f0f0f878300d09cff003ff803ff805034272ce77399ce673cc034270ef7bd6b5ef7b503426ca9694b4a5a59818634eaaad5556aaa030c67d6b5ad6f7ac030c64808220882720650c7b249b249ae032861ad6b5ad6600ca17aca288b28a28ca2b60344980ca2772ab2aa8aa8aaa440d10803289ab2288a32c8aa7c0c393034497ac8cc8c88c88030e500d82531
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom53 : ∀ r ∈ AtlasPacked.projected data53, LocalSafe 15510 16479 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data54 : Nat := 0x5156515655154555455954555655ce0685601935c6b5a5296b5ad29840684edc3c3e3e1e1e1f5e03427582ab12aa04aac0aab12aa00aacc00c30c0342b3aaa80012aaaaaa0012aaaaaa41a030c140d0acbb9dcef73bdcf300d09c318e318c738d200c31b2b5a5ad2d6b660618d3eaabd557eaa80c319e1f01f01f0180ca192e718c6319c819431ec936d936b80ca187bdad6b79803285eb28ab2ca28aaa8ad80d12603289d924c28a2ca2ca288a07627c1ca88030e500d8452f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom54 : ∀ r ∈ AtlasPacked.projected data54, LocalSafe 16479 17508 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data55 : Nat := 0x71f1f1f1f8f8faf01a13ac5558955415562555895541556600618601a159ff81fffc1fffc0a0684e5ddef77bfdeef980684e18e738c739ce900618d9daded6b6b5b3030c698007fff000040650cf1f81f81f80c0650c9739ce718ce40ca18e8a2828a2ca2c28a28a0344b80ca287bdedef79803285eb2a28aca2aaca8ad80d12605289daaaa8ab2acaa7c0c393034497aaaaaecccc9f072a200c3940360d4ffc00900ca94af
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom55 : ∀ r ∈ AtlasPacked.projected data55, LocalSafe 17508 18602 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data56 : Nat := 0x44515655154559645114659545590061a101a15b55055525556155615561556155650061af01a15adfdfcfe7f7f3f8c034273a030020200600680c31cb3319999ccccc5c0c31c39ce73ce739f200c31b383c0e0783c940650d3003ffff800080ca19e7f83f83f8180ca1932a0ae2a0a92b4aa2aad03600c0d1390328e3a2caaa28b2eaaa2ca200d80a0344b80ca38787c3e1e0703445eaa152aaa002aaa0dc0d83603449db0a292cacb6a181ca9f030e880d835f2d2c282808501581f032a94fff00900ca94b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom56 : ∀ r ∈ AtlasPacked.projected data56, LocalSafe 18602 19764 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data57 : Nat := 0x1ff1fe3fc7fc7fb381a13c6f7bdef7bfbdef840684ed5554aaad555aac00c31cecccdd99999999a030c72ccee6677733397030c70b33333111111603286ce0f07c3e0f25019434c01fffff80020328679fe1fe1ff06032864cac2a0aa2acab2a8aa0c0d1390328a3a2aaaaa8b28aaaaca280d12e0328a1aa42aa00aac0aaa0f030e1c0d127aaa54aaaa06aaaa09030edc0d8360344ddb2a292cacb2a7c0c3a2036097b33331f032a54fff80900ca94b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom57 : ∀ r ∈ AtlasPacked.projected data57, LocalSafe 19764 20999 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data58 : Nat := 0x16db4924925b6dc8030c76ad2d2d2d2dadad401863af555eaabd557ab0030c73b3777766666ee680c31cacccccccccc4580ca1b3c3e1f0f87e940650d301ffffff80080ca19e2aaaac2aaaa90aaaac880d1060328a4aaaaa8aa2acab2a8aa0c0d1390328a38aa02ad0aa52a02a8200d80a0344a1abe2aaf2aab0aab0f030e780d8070344deaab4aaaa84aaaa8240c3b603449da3222cc88b22180caa2056097b333b9f032a54aaaaaaac10e0346900caa4af
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom58 : ∀ r ∈ AtlasPacked.projected data58, LocalSafe 20999 22311 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data59 : Nat := 0xffffff00ffffff1ec0d09ff3333766666666f500c31e36db6da496db6dc8030c76edadadadadadad401863ac12804a002800bb03287394a5294a14a52a40ca1cbfffff0000001800ca1c2cccccccceee580ca1b2a90aaa12aaa42aa84aaa1a0345280ca2a6442aaaaaaaaaaaaaac1310344080ca29eaaad555aa880d1193fc00fff80181a231c554156855c55415418061c401b0140689c355d555e555615551e061cf01b00e0689bda05554a805555a0481876e06c13b3c3c38180ca95e2d2a2a2b2a102441f032a94ad2d2380d194b2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom59 : ∀ r ∈ AtlasPacked.projected data59, LocalSafe 22311 23705 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data60 : Nat := 0x18e1c38e1c38e1c3b601863fe66eeeeeccccddea01863c5165069041a4165041841a41459470194900a196d4c9324c9324c920032875aa54a952a54ad760650e7ad4a5295ad4a548194397ffffff000003001943845358525657545456565455381b08e0688b01947655615552555495550555534068a5019454d696b4b4b4b1034467accc888abb3332aa88c703600c20aa20344e4ff807fff8060688c75591919191919191e061cf01b04f6855556a015555812061db81b04ecf1f1f06032a57aaaacaca8aa103467c0caa530
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom60 : ∀ r ∈ AtlasPacked.projected data60, LocalSafe 23705 25186 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data61 : Nat := 0x31e38f1e38f1e38f6c030c7f98c6318c618c63160328789e1c1c1c3c3c38380ca1da99264d9364d93400650eb54a95ab56ad5aec0ca1cf5ad4ad6b5ad4a9032872fffffffe000060032870aaea8acacaea8a8acaca8aa703611c0d1160328eca6d926d926cd01a234c45114511659144196456e06c1881a253d564645555d9d155466381b02c061d101a2725555582255555555525a06c0181a251c954a95502552855818061c401b050d555546464646464781873c06c13da55555681555560481876e06c13b7e7c7c180ca95e2b4a9ab428280d8840710840d1b531
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom61 : ∀ r ∈ AtlasPacked.projected data61, LocalSafe 25186 26760 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data62 : Nat := 0x63cf9e3cf9e3cf9ed80618ff3c3c7c78787878701943b5b66d9b66c9b26800ca1d7af5eb56ad5ab5d819439d1144511545519445114451154101b0520651655555555555555555570208821606c1301a2c00651e1739ce6318c68e0688d914514594145145141051618187340689535164514459545d565914a81876e06c1881a273d554755555999555574b01878e06c1101a27264516411641265126512061d681b051c955a95581552a55418061c401b050ffffd5553c06c0bdb24924993032a5d8aaa4aab0aaa840d186032a97b24a449709291248a03629020b040310840d1c530
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom62 : ∀ r ∈ AtlasPacked.projected data62, LocalSafe 26760 28432 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data63 : Nat := 0xe738c739ce739c580ca1e2f8f8f8f8f1f1f0e0328768a2ca0b28a4a28a8a2ca8b28a8abc0d1200328b5a88ab32a88ab32a88aa22ac8aa180d13b0328b3a32a8ab2a8aa2acca22a8ab2ab50344a40ca2caaaaaaaaaaaaaaaaaaaaa17042c0d8260345800ca3c2e739ce739cf1c0d11b2a8a28a2aa8b2cb2ca8a2b60360680d12a6a2caa2aab2a8a2acaaab70360c40d129e5144aaaaaaaaab0414580c3c70360a4c8a2c8a2ca32ca34ca240c3ad0360a38aab52ab02aad2aac300c3880360a1b9c6318c300ca97b6c924db260654bb6c9b26840d195e8b4baf34a38251840310680d8b4b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom63 : ∀ r ∈ AtlasPacked.projected data63, LocalSafe 28432 30209 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data64 : Nat := 0xaaaaaa9555554aaaf40ca1ff2a0a82a8ab2ac2a0a82a4ad2a8abb00d1160328b8caaa6aaa4aad2aa82aa92aadaaa460360840d10e0328f6aa2caab28aaa28aaa2ca8b28acabc0d1200328b5ebdfbf7efdfbf760650e711111111114644644444111110406c1a81a25956b5ad2d6b5a5301a2386594527175b69659793580168ca81876e06c1cfeba555555555555aba22188cb01878e06c1c95965956597659455960039512061d681b071c549525415054051305881806553d20964b25129148944b26126c1d1a20810e425893032b1d8ba8b8b2cb6a9c1c4110362840d1b5eaacab2aeaa100c40a0362840d1b52e
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom64 : ∀ r ∈ AtlasPacked.projected data64, LocalSafe 30209 32097 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data65 : Nat := 0x400004200021006c034478caaa2aaa2aab2aaa2aa92aacaaaa10344380ca2db54ab55aa55aa55e0688eb0ff807fe03ff0180d11cea22222222aaccccc888aa2222080d8350344b2acb32c8b228aa2c8a2288a2abc030e980d12c3ef7bdef7bdf1c0d11b2ca2c8348b28b2cc348b2c3030ed80d82a72cb28a8a2cb4b2ca4a295030edc0d829f54aaaaaaaaaaaaaa000c0cac70360a4e0781e07c800654c7b692496d97032a61b9ce73de300ca97a8b28a2aaca28b29b03464c0caa77ad2da82b2a901cb040310280d8b52f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom65 : ∀ r ∈ AtlasPacked.projected data65, LocalSafe 32097 34103 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def dictionary : Nat := 0x142850a142850a1420bd7af0a142850a180a142850a142850c000a142850a1428600050a142850a1420000610a142850a100002c850a14285080001242850a1428400008e142850a1420000350a142850a1000017850a14285080000a42850a1428400004a142850a1420000050a142850a4000002850a14285180000142850a1428a00000a142850a1440000050a142850a1800002850a14285080000030850a14284000001642850a144000000b2142850a1800000590a14285080000029af0a142840000014c2850a145000000a6142850a2000000530a14285080000027cf0a142840000013c2850a1430000009e142850a1000000490a14285080000023850a142840000010e1850a14200000086bc2850a1000000430a14285140000021850a14284000000f5e850a1420000007a142850a18000003d0a1428508000001dbb0a14284000000ec5850a14300000076142850a1000000350a14285080000017850a14286000000ac2850a14300000052142850a2000000290a142850800000128b0a14286000000942850a1450000004a142850a2000000250a14285080000005850a14284000000142850a1480000000a142850a3800000050a14285180000002850a1428a000000142850a1440000000a142850a1800000050a1428508000000061c214284000000030c90a14300000001863850a100000000c2f4285080000000615e14284000000030a90a14300000001852850a280000000c214285180000000610a1428a000000030850a14400000001842850a180000000c21428508000000059a61428600000002cc30a1420000000165d850a200000000b214285180000000590a1428a00000002c850a14400000001642850a180000000b21428508000000053a62c284000000029d30a145000000014e1850a180000000a70c285080000000537a14284000000029b50a143000000014d2850a200000000a6142851c0000000530a1428c000000029850a145000000014c2850a200000000a6142850c0000000530a14284000000027a50a144000000013d2850a1000000009e2c2850c00000004f0a1428e000000027850a146000000013c2850a2000000009e14285080000000499214284000000024c70a14200000001254850a1000000009214285140000000490a14288000000024850a14300000001242850a1000000008ef4285080000000470a1428e000000023850a145000000011c2850a2000000008e142850c0000000470a14284000000021bd0a142000000010da850a10000000086bc285080000000435214286000000021a50a143000000010c58b0a1000000008614285180000000430a1428a000000021850a144000000010c2850a18000000086142850800000003d7a1428a00000001ebd0a14300000000f54850a1800000007a142851800000003d0a1428800000001e850a14300000000f42850a10000000076ec5850c00000003b761428e00000001dbb0a14600000000edd850a10000000076bc2850800000003b4a1428600000001d9f0a14300000000ec2850a30000000076142851400000003b0a1428800000001d850a14300000000ec2850a1000000006ad5a9f180000000356a1428800000001a850a14400000000d42850a1800000005ebd2850800000002f5e14284000000017ab0a14200000000bd4850a1000000005e942850c00000002f4a14284000000017850a14500000000bc2850a1800000005e142850800000002b0a1428c000000015850a14500000000ac2850a180000000561428508000000029521428e000000014a90a14500000000a54850a10000000052942850c0000000294a14284000000014850a14400000000a42850a1800000005214285080000000254a14286000000012a50a14200000000942850a3800000004a14285180000000250a1428a000000012850a14400000000942850a1800000004a142850800000001f3e1428800000000f850a14200000000742850a180000000162c58b1400000000b162c2860000000058b16142000000002c5850a200000000162c2850c00000000b0a1428c000000005850a14300000000142850a6800000000a14285300000000050a14296000000002850a14900000000142850a4000000000a142851c0000000050a1428c000000002850a14500000000030d30a200000000018648514000000000c324286000000000617a14500000000030bb0a2000000000185a850c000000000c2bc28a000000000615214300000000030a50a280000000018528508000000000c274284000000000610a14800000000030850a380000000018428518000000000c21428a000000000610a14400000000030850a180000000018428508000000000b36428e00000000059b21450000000002cd90a200000000016698514000000000b33c28600000000059921440000000002cc70a20000000001663850c000000000b30c28800000000059761450000000002cbb0a1800000000165a850c000000000b2bc286000000000594a1450000000002ca50a20000000001652850c000000000b214290000000000590a1470000000002c850a300000000016428514000000000b214288000000000590a14300000000029d30a200000000014e48510000000000a71c28a000000000538e14300000000029c30a200000000014e1850c000000000a6f4286000000000535214300000000029a50a200000000014d28508000000000a62c288000000000530a14900000000029850a400000000014c2851c000000000a61428c000000000530a14500000000029850a200000000014c2850c0000000009f3c2880000000004f9e14300000000027c30a200000000013e1850c0000000009ef42880000000004f7a14300000000027bb0a280000000013d785100000000009ebc2860000000004f5214500000000027a90a180000000013d285100000000009e942840000000004f3e144000000000278b0a180000000013c285200000000009e1428e0000000004f0a14600000000027850a280000000013c285100000000009e14286000000000499214400000000024c90a1800000000125e851000000000092f4286000000000497614500000000024b50a18000000001257851000000000092bc286000000000495614400000000024a90a2800000000125285100000000009294284000000000491614300000000024850a480000000012428520000000000921428e000000000490a14600000000024850a2800000000124285100000000009214286000000000478e14300000000023c30a300000000011de850c0000000008eec286000000000475e14600000000023af0a200000000011d7850c0000000008ea4586000000000475214300000000023a50a380000000011d285140000000008e94288000000000474a14300000000023a50a100000000011cf85100000000008e1428e000000000470a14600000000023850a280000000011c285100000000008e14286000000000438614300000000021bd0a180000000010d7851400000000086a4286000000000434a14400000000021a50a180000000010d28508000000000867c286000000000433e142000000000218b0a280000000010c28524000000000861428e000000000430a14600000000021850a280000000010c2851000000000086142860000000003d7af450000000001ebd0a28000000000f5e85100000000007af42860000000003d6a1440000000001eb50a18000000000f57850c0000000007aac2860000000003d521450000000001ea90a18000000000f5285100000000007a942860000000003d4a1420000000001e9d0a18000000000f4e85080000000007a142900000000003d0a1460000000001e850a28000000000f42851000000000076ec28e0000000003b761460000000001db50a18000000000ed7850c00000000076ac2880000000003b521440000000001da50a20000000000ed2850c00000000076942840000000003b161430000000001d850a40000000000ec2851c000000000761428c0000000003b0a1450000000001d850a20000000000ec2850c0000000006aa428800000000035521430000000001aa51618000000000d5285100000000006a94286000000000354a1420000000001a850a28000000000d4285100000000005ebd78a0000000002f5e14500000000017af0a18000000000bd4850c0000000005e942840000000002f1614300000000017850a40000000000bc2851c0000000005e1428c0000000002f0a14500000000017850a20000000000ad28508000000000562c5860000000002b0a14400000000014a90a40000000000a54851800000000052a4288000000000295214300000000014a50a28000000000a5285100000000005294286000000000293e143000000000149d0a18000000000a458510000000000522c286000000000290a14800000000014850a38000000000a428518000000000521428a000000000290a14400000000012a54a60000000000952851c0000000004a9428c000000000254a14500000000012a50a20000000000952850c0000000004a94284000000000253a14200000000012850a5000000000094285240000000004a14290000000000250a14700000000012850a3000000000094285140000000004a142880000000001d16147000000000058b16380000000002c58514000000000161428e000000000050a14e00000000002850a6800000000014285300000000000a14296000000000050a14a00000000002850a4800000000014285200000000000a1428e00000000000c38470000000000061c230000000000030c71c000000000018618e00000000000c2f4700000000000617630000000000030bb14000000000018578c00000000000c294700000000000614a280000000000308b14000000000018429800000000000c214800000000000610a380000000000308518000000000018428a00000000000b33c70000000000059923800000000002cc71c000000000016638c00000000000b2f470000000000059762800000000002caf14000000000016529000000000000b29450000000000059162800000000002c852c000000000016429400000000000b214900000000000590a4000000000002c851c000000000016428c00000000000b21450000000000053a638000000000029d318000000000014e78c00000000000a6f4700000000000537a30000000000029bd14000000000014da8c00000000000a6d4500000000000535e30000000000029af14000000000014d49000000000000a6a4500000000000534a40000000000029a514000000000014cf8a00000000000a62c400000000000530a600000000000298528000000000014c29200000000000a614800000000000530a380000000000298518000000000014c28a000000000009f3c7000000000004f9238000000000027c318000000000013dd8c000000000009ebc5000000000004f5228000000000027a51c000000000013d28a000000000009e2c7000000000004f0a580000000000278528000000000013c292000000000009e148000000000004f0a380000000000278518000000000012648c0000000000092d4500000000000495e30000000000024a9140000000000125290000000000009294600000000000494a280000000000249f180000000000124592000000000009214b00000000000490a40000000000024851c000000000012428c000000000009214500000000000478e40000000000023c71c000000000011de8c000000000008ef4500000000000477630000000000023af14000000000011d590000000000008ea4600000000000474a48000000000023a514000000000011c296000000000008e14a00000000000470a480000000000238520000000000011c28e000000000008e14600000000000470a28000000000021bd20000000000010de8e0000000000086f4600000000000436a38000000000021b514000000000010d78a0000000000086a4500000000000434a280000000000218528000000000010c290000000000008614700000000000430a30000000000021851400000000000f5e8a000000000007aec7000000000003d762800000000001eaf1400000000000f558a000000000007aa49000000000003d523800000000001ea52400000000000f5290000000000007a945000000000003d162800000000001e852c00000000000f4294000000000007a149000000000003d0a4000000000001e851c00000000000f428c0000000000076ec6000000000003b5e3800000000001dab1400000000000ed4920000000000076a45000000000003b4a3800000000001da51400000000000ecf880000000000076744000000000003b0a6000000000001d852800000000000ec2920000000000076148000000000003b0a3800000000001d851800000000000d5a92000000000006ad4700000000000356a3000000000001aaf1400000000000d548e000000000006aa4600000000000354a3000000000001aa51400000000000d4290000000000006a14700000000000350a30000000000017af2c00000000000bd78c000000000005ebc5000000000002f5628000000000017a91400000000000bd28e000000000005e946000000000002f4a28000000000017852800000000000bc292000000000005e148000000000002f0a38000000000017851800000000000ad48a000000000005694500000000000295238000000000014a91800000000000a548a000000000005274800000000000293a20000000000014852c00000000000a4294000000000005214900000000000290a40000000000014851c00000000000a428c000000000004a94a00000000000254a48000000000012a520000000000009528e000000000004a94600000000000254a280000000000129d10000000000009458e000000000004a14b00000000000250a5000000000001285240000000000094290000000000004a14700000000000250a3000000000000f8524000000000007c290000000000003e147000000000001d163000000000000e8520000000000002c59600000000000162c8000000000000b16380000000000058524000000000001429e000000000000a14e00000000000050a6800000000000285300000000000014296000000000000a14a00000000000050a4800000000000061300000000000003096000000000000184a0000000000000c2480000000000006120000000000000308e000000000000164b0000000000000b25000000000000059240000000000002c9000000000000016470000000000000a6500000000000005324000000000000299000000000000014c700000000000009e600000000000004f28000000000000279200000000000013c800000000000009e3800000000000049380000000000002498000000000000124b000000000000092500000000000004924000000000000249000000000000011cb00000000000008e500000000000004724000000000000239000000000000010cd00000000000008660000000000000432c000000000000219400000000000010c9000000000000086400000000000003d2c0000000000001e940000000000000f4900000000000007a400000000000003b300000000000001d960000000000000eca000000000000076480000000000003b200000000000001a980000000000000d4a00000000000006a480000000000003520000000000000179a0000000000000bcc00000000000005e500000000000002f2400000000000017900000000000000aca00000000000005270000000000000292c00000000000014940000000000000a4900000000000004a6800000000000025300000000000001296000000000000094a00000000000004a4800000000000025200000000000000f9400000000000007c900000000000003a580000000000001d24000000000000059600000000000002ca00000000000000a780000000000000538000000000000029a000000000000014c00000000000000a58000000000000005000000000000000260000000000000012000000000000000880000000000000040000000000000001e000000000000000e
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def witnessWord (code : Nat) : Nat :=
  code % (1 <<< 15) +
    (((dictionary >>> (65*((code >>> 15) % (1 <<< 10)))) % (1 <<< 65)) <<< 20)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def decodeFix (width : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, prev, tape =>
    let n := prev+tape%(1 <<< width)
    let w := tape >>> width
    let row := n + (witnessWord w <<< 34) + (witnessWord (w >>> 25) <<< 162)
    row :: decodeFix width k n (w >>> 50)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix046 : List Nat := decodeFix 23 5 169014533 0x10e01172c40040210fc1f8482c7606697e3a2b4210b80002096f921a9a04660901030c1884110524ad425f000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix047 : List Nat := decodeFix 22 40 179136044 0x7bc29000e00800c5f142021b0900ed85c18722c1bfa000734237e74a0055d3401b87221c6d41b70a808ecd55250380b6c4602fc2d5be14c10d1e201947ec780601bc4060560234de15c0c13f4038859301208493058083069cea26452a4941f50d07b808811a2ba0738c461767c0ec07e069c2a45c2d82842d40ca0130867141600c2067d3ab530001e74280ac4193f842405d916004601d8381006c032006036f0c11407bb3c0054426241342528640a943aeb47ac22b87a0ba0d80780fc15bbe4002a0fddb67844c96c04302168a1344ef2541084541c500016144c09008879735809dcc0026cd06328981348c607b2f14d489c234b480ca429ccda6815a97203600f8550003321520cc413e872e409522601dc29dea7401d811c0d3ca605f04c1c74040584eafb42400ba1e203d0049ec1106121e818908d85589820842a0efc5fe7a2341b431408291474a520391466037c90dec4b08805363848002946c03be9ae184000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix048 : List Nat := decodeFix 22 39 202694348 0x3d41acc4e024c12fae3c81f218c046c128c48e858241a25040254400c068a3c014409e3d8f40d121a0234120f618c033d6e005c942e713c11993005987f65027c0ecae2058c05a9022418c9c40b98074345381548340271bee2029428b03e0858cb0524f406f0c802103c76e1cc074ac4028c6eb9b03003ec0601bcdd9e8adc0b022405402a3bd18c10e1e202588589f0d82d904a160073c7d8e41060fc049878855718064574031d09a496e417f1aa0091515f3a70943a5207e8ddceb8f007e008020cb3b1d26002d14a009df11061e020145c07c8211fea1813d07000a04529a348077c820102590c58e816cb34040cb383e7dc27a54002786c0519941982260648aecba93c08c40801dc375bd4d413a2ca07857a4ec89807f2860191a393400029a1a812d0d414b11023426a095c644ca6c028153601c0f131121421642c0c1896ab0194076294001803f008502360ac091828ddf1201c8012097400000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix049 : List Nat := decodeFix 22 40 228589370 0x5101c08e205d1128336781443780020055298fc0fa47800c48e8bd94c1c795e077c16b902201293a403b40b1e75a80ea0ac052c1f72bb080b387400d423f672600ee31a0624ae8c14d80fbae2021433b1600432faae134810143a8014dc5c0684be34417c0df01801d153beb02006bad400dce95351542e084413d0fa41072c3aa0180cd0934263e00498e600b0380b23f43ca55c1bec02ddb03812aa9600a07b3515a80eda6a02b8039e41782af13807850beca0e402b53401190d8141340bcb700330540bd41011bc060028cab841202729c40460864333540fe42200a413c2930c0b518804541ad759e414725206510dc764cc06644002d8740b81e81bcb9e00325e8c13b01cc24204688320806813d38c0917216a27901afb8a0749f73340340711240341f6488a700c11ea010982ab715831db7217d0567c600415e42e050c6ad135a41de84e08c00afb615004410c00a83d113770069d1c02f0f014129c08c1c4039400000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix050 : List Nat := decodeFix 22 39 257653538 0x90423409c0d60e10066343b144c027c8e3e022c08153601bca206f2a81d89700c6ce6d6c8d8128d020338367416883102d80a7c33e46418383c1013146b133a68579b1a190ec26c24280c2414002d1bd311502e81d60c74557700e41aecf2090077d66758084534026858cc8a4033b89816dc4ae4da681388ac08f81334db081f00860f3cd75b64a81aa96600a8eb10d150665a102e04ea7740bc1022320144577a723014511609d56989314c8260002b9896eaca6c4cb00006d8ccf5a66414dc2805441fd2e1c8134be6088d44a35a240ad16e0494e6d9f7a809628a0118524f757802ebe001094870d590099b4203f18a4670201a68800a019a0d61557d2c287a9c93df240013684608836ed21810101bbe04249e3944f41118a60365614e125013c22403141dc551081c20100144146ac09849a04c18041bbca0740fb5a002188bdf15740dc0fe00280a87e55028925204b42bc2607c0629c001e000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix051 : List Nat := decodeFix 23 40 290914256 0x43418c072039d8caec51c0bdc7e040e28c7a12910308d03180cc4561a80dc3f8014927ed81f8204d86065819b360c80db1b103cce5f681c40d0d0b05460f4cb13282696d40a6056859a6c33d42806603c922a8811c54604c801f0fa21042c2e82091b9642fc84a836408b88f2e93102a88e20decdf0b629207522e00b62e18b03712366203e401aa6cca06f336803480c6424fc07d82600ec472ec51c1f2e090abc03a2b482044144816d0677e30a867ca1802c8bc0cd0ec24d2521260222faa640491a801767fdd3d09056a29824a1b4c810a019746807402db2863410ba02075409c335861535b10180b6622290128169065f21db4ec686413102d0cde55a9ac16c86a0858052fb3b419d00102283f747c4d0a4b0182b813fc0204019475c02f11dea367428acb60a2021bee48c029d5f007003387dc7008c1100392d7e4827038364004185cdb4b083848fc059885264c0e0a9ce3044a42e4c05404342901180b20d48c80bf8e8037800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix052 : List Nat := decodeFix 22 40 328141292 0x6fc20f2c40b2d0d4930440a418803aa714b500c1b5d0a0a10c049b91c1ed35208d47bc9c4680bd07201e91ad6b3b406496a020d375710240a54500028a1bc28504c7d7c12b4dbc2d7bc2be212120c87fcc23c1e9c9a0b9851edc510111aa6005b36d329942159880f463a6ff5e01c425a05dcf280baac13e26a08cc1973d9783eb9181ca1088df7d4134caa08f3875012b41bad42096071c82a700e111a013c13ef316c0df4be0491479cc3546d2364286c2b1a9b081efcc40980f851494c24107205484761c2f428805e0688673772080a72c4029192a6e1f80db500048d5c59d5ac4339e2129c0c02d1e80c8cb804bbc480c88803a2aa017874c016703b031a18809f29d8500d9d1e02e4322b91503f2a4a1b9d5240308809e54a0071100012340342be0154415866344d69e20dc90cda355c17747404ac0ada37b40f3a620094fdd85620158856016d08cea3880a99660018ef7c624406704801905b2c989012013a014000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix053 : List Nat := decodeFix 23 40 370730852 0x1900461e401661aa9bc285c400626ba1446c0540a3a3100500b37610e81dd274028153cc632014505605d588f4321e08000802fe1ca8680012510700d51d3d42200ca47142220b533504c4a000005008ea1c43c13005c032407eac85119eabe84280f5a241c838f4e00c788f4395601034a40598d22221560ddac302523b2d10d507993880432e045e53833055c1611044963c81fbd8405606b6748a40fc54002b63c2aa86511f294810637c5a948080982c3418603d50b45a3b121968f0ef5b7214669b0238106a1c0005feed82c002efbc2384f82b01438d67be964181524013c4bd3e026047d72006432e74e7305e2e700245989032980cd6240110297b7a6c1a74a609507619d3f6066666025844f5201307f20180d350001c2704d128812893ae6e5c803e0c001a67506153603c40400dc1381b0390f7c00877410f11126027e0440b0810e8a35844e40a0858332040461e26450b6c50ac86140a950b0068247fa41e0c7d1003c1000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix054 : List Nat := decodeFix 23 40 420798779 0x4097a7a01b4237dc82009646a0266381fc12f2a996101290b0dea948d48adc513847ce59100cf1aa0150465b8c8817b53600a43a8925db01b82d801c0877bcb304749201d58e31486ec32a288138405d9f1e41c19440872fa10e9ed0716fd810b1aae6b0b87ef91c00fbb65e025c02e95800889ab3645c0c888e019b1bcfbd34037d5381b42c307004015460405a2657349681b5cba09c43313200416042b0968036fb62c0364180170427b8a59825600809485a6096cc1fabba0ea02fc1628a22612a0834455004b80442b580eb02ed1653020800806a9a5bc3258089ae00330ed70e3821a242d07522da35c680124b9000d08e5c60f024e90c03db137b505005944c02c0e979008248c9290e0005cbc9da0e949a80b705c8bc3287f28980f78c747038807f8100335fa866b8a054d5700b226709c6902de00015d3a24145c82780c00c38d701f4a88f9cf439189abbd06a027963003c035f4e14032e4a811713aeb67403532300bc800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix055 : List Nat := decodeFix 23 40 475609067 0xbc4e14b6058809c7555404a21f00ce0be9eeb108b25d805c482070bb805c4ac0218fb3702944c1af419d90c40eb46095eb5026a4669396c035e20819d0418c95a06828b42602c47bf000150d4408b8ce0df2b805647f0058190f81cd04128581ac257532948ef80d83838d2d027101b939c06fc6c1519e41bb9650db66c2cae8c05d54180671b900d01820269801101fb8130811c8480718a0a6bafc0b807f011e0fbafddb07e24783312a79c95790e12ac4a0c5372309c0842d802203a23aa2016846b00bc807a686b042c9b819c20ec809f00764c800e0fad0d7d80728c8031cabad412c169c01044a5e827d870b32ce01d941a24d0a050e1b023880f97e0e84be2160924104b806a0fd93c01f25b2dd58201702a008783ee1331825124c02a1320cf8500ec5600454413809b617ac3902c25e2870d509a2d200cea963e694829859c0c284858b3c80ee36402701c23785612c82b02fe555fd9f802b4f080678017fee604ac10805c800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix056 : List Nat := decodeFix 23 40 533685392 0x64c411d380da4bdb194ec06c43500229a57a4f9071ef3019deafb462584747b012f1f157167c0bf94a04c8aca11c2807b8ee03222205c008075ce3026e0e5f214a09a451c3488b97cf7b417540a07dd034164e427a1c60b0a4346d1630d550184e8c59280d802f50d4104068d6900c4122d801c44fe3c0e41f4507005d09d32a99082c00818c388830f7036c54807608e9598b824a81207e9587a204809562502902b19585715241b02920b886c750578b3c24a93d2c899c1ec33e099c5e62a9700a3aac05085c2441ec1b094404240919864b073822c16380cddd25803201000c44f2d3c5e095e0d03aa0125052a09a2d501640437ca46011f358029076233588287274026c51f94a9a263d6d02de00966d4609164581be5bf3da3d87022583010535a40e81c012206c988d7980809ee48009c010cc80f13582a06790bbc74a6092106007f26e80016047f1561a06124bbc52129d6f06b4c3ace0b3070a3b81f8606e04bd0880860139000000 ++ decodeFix 1 1 601365914 0x29e079e9501d0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix057 : List Nat := decodeFix 23 39 603002384 0x5440680bb007a9467f66503cc2d0143764fbf14015266000fafb4526441c50d80aa0a9e2130a1040a5010408f0ae440ec25f85de0dc48e0487b885001c02d8dc04c28bd7204682cfc73b618481507a4163615f02ce6f709f35c81d6c085c02381490589cb4ac37dab005445456bb2a052003006ab5f951300bf16601d7524b98bd160a15470bc606026940beb380340d798086a0c652c049829570686032a2a00051d81be1c95993543198aaddb89831786c0849c2c0ac2a1698d100b22bbb4ce20e1abf816d2962031485dc0080d1d7d66807c064cca02300484b5960b6ce204e8a866c2a611631907210a54153d06236381819966c885846b14a0f5978ac73c60e2c6704960e6160b803d61a801427c0672c05d515415a843e1bb1c94309242b1bd6ab87211f615069e2866ee5401971600c411006a0402705d80e81872b44a85191ca140026d2ec2a0899640439e9e8f8cd0eb70a030e07562b1384129c0128000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix058 : List Nat := decodeFix 22 3 671917304 0x202ccb820019e54ea7fc350bc6035352e51ad831ece8064800000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix059 : List Nat := decodeFix 24 40 684687776 0x1bc99e812063cb13c7a0a04305700b51520ca3543c83640d886d002d5d0488d182113b91009082573300a2c3065d1270c5c2704d12f4ed3310272af4069c848a845408571d030e1a9a099a4a9fc76167ce078ea4804d4cf00a8040e6058435ace000680ab7c98e067af7004f07cfec8e81d1104077c1d9b447c036d5400a30ed24376c1c78060cc2125770df095a9601ad033b405c42ceda006c039c9fd7a06bd4b80bb0e7e7020012a03e06ac056f295809b80f00290166a41502b606c0a4c38d5644511709701851caac002484283e0214131280b5017129800a2149da2dc3c900215b51d63e66505e671021611aa354ac81383c3f6039b928140bfe230132508803518208cf204d097cadc130250f4002a12c7f585035f25a082c0c5a7a1411673707e614615a0041d0cbc00ac643e008312a832092b7763ac32807d96e021050d8712a087c84820b5b34259e8701042177467b9546412ec8805c313d2e971869b9c607dc9a72387f0b002b044d000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix060 : List Nat := decodeFix 24 40 768140942 0x4e4a9737452ec082b54dd1cda0185920fb56e9c852ab8c14608ae1c04522ca73876703109b09cc71c945a58a84886d451ce05141509b13971c36d8b016903b27899e1a322a85a60912fca6c3ae5481d2548b93dba07a53c001f0940b30b010725407c40c0d0a1510e6b581e615f2e57205f52542edc8b2c48550cbb36801d103b4b398365cca1590421ed8b90272bb00991ad2704f42018ca074d93e3246b1c8e950e05017c7c01027434002d40336486410042486cf25143909c19c9940519d4bd9d160704d581421668f08e82afb7c053c938e2d2a12d6b5832b62af216c85efa60167c36d680f2255a228c520562236d45071ac27c4d6e684450b60d8031d5081aca7026919e0a800aaee273061a9b8300279ddd3c8493584060e76d249b32a8279000b07e612a2828e16e138c05e4b98e17021a09f420b4b8b342689b8017a39c6a01401167d8041615678b4192742834ac2f11bcdc06b49e82b710f7e2718489082147ca4c868e208ee0a0377000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix061 : List Nat := decodeFix 24 40 865273727 0x6854553821284fdc0455271d2989340925d40a85e0812042d1d837d36040ac501ba59315115a525808f5f8333a3a753a32790ab30075bd63817aca605945eb4b01c054eef00250b9b2013c252d1e08e0cc08428e2654018fe536fd98008662d0c01a03c2b518e076e7983aa0f3e5e71c4469081efd46772d6c02490b008e3e3ebc5043358e40584217dc52b11402a8292376b815e809b20402f13e00258c1d110b09085987431c858984e2bb0275c051b064a2300580da13c00817b98a03de4b136c5414330a81b30cd8e18bc66d0e421e94e35480232fe25017f021d5f6dc1659e403f88d35956b15de39055002474485c20931e097c0ccd38d51fb096065ace8cb0b244741e4199ca79814451962ed880e25861b4dd07282c10681b7500fc0ace4003e71aa3b161024a07c0784cf2281dc0bc2b884f1836499604256a6c10345730010906e48c02c001b6a232057bb640fa812012c0a104ccf868c0bd25ea984ef0e40bc4fbaf1846043942009c000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix062 : List Nat := decodeFix 24 40 978074030 0x4982d698e147d4647d40217327789990156d807c21659404f10ec4bc052fdf0a85dd23afc90043060a80b66a05845cf14301b8905192a9248823fbb60f000ced4a050510a3012a030b313c81ddcfc0511b48bdcf308153c83380b208937819da0609108b12c86605266c02391fd238854f0cd383dcc636dd44108900083b729d9ba2203010aa0a082ea4b69c2192008af651eb47a70466ad60eca36562c9712b61d075b4d4be83542771e010440a573a87046cfe81434622a9788292d3603dc1e2d6e6a39780109ec368a4b4d84e6cfe0e34af3a947514f2d684d9189edfa702b7bdc034040b5dc5609480a017142a1371d84eacfc00a85f221a7d1ca47105ad4b82c810463fce6090149f0886c166e9e80851caf4684029007601b587f560e90a00e6806f58a89e3cc44399216e867735ac501203f802222bacb5e8b85d1220054ecddd24064ae880c51562076581ce4ac0498c035f53607eadb03a821e02b67809cc5003b0375b368e0f4e9000d5000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix063 : List Nat := decodeFix 25 39 1102609826 0x3995ef830827889b62d0a3702148d8110e9c609431380102360178e63382d4a3605709cbc4ca88e5e15418f01b5af1bd09e21e042e03f661a4415620f07305f091300411e0a803d866dbc74e868f76c0279f774143c05534c01c9249ba922e10466e067614ff4c1d0345ad80b042bd7cd020ef913c0498c8d2663b09cae980383ab84f014243c4b0de0cee2e79380b5802021014f1e48e887900422980fa35c0512fb43063f1bd8a3a540e447a04763420424a88961c600187e67ec00888e46c3ad80f087cb818512e898a2556665803e9c4f0834089da89c88bb8121ce02261fa0083b1718052026424e3b0dcb2d00ea03879945e1d8019051a06510905057e57600f0017e98fe834c804129974a9e21870b34da46c06af06a34265d9907101458604a892538c01d480da69138d184dc4fc1b811992a113b02025d013c024088eb44f16da54a0748bc3178fa053e0dd6fe2c172414039212720561313653d84b253dce70123b144303f0000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix064 : List Nat := decodeFix 24 40 1254368264 0xac8752b1e2968ef8d055d151c9d899e6be79785421c380061458ebf6950ea810004e104b9209c3d343601643bc844190ef50904c742e3a64f46b00740688a9ed803e05df68804228546b39859a054132c23e9c97c0cac1605dc14d87cad4224b400ecc9914a24b15d87304136cae757b42143e801284dcc89501fdf5f0c803ca40d13c61b23413255ee7966520aecf00859b57fa150ff007632b4386334e4140d0c82d31ad1b96cc4a2b1c1ee21a7b684a293e95882d122da58547798fe27cc56b698300822e1008438bd34854e759cc37ad1becf0b815f6e1819b812b472602145860fdc18f7e00102ef4a815888597515441598a07500d79ac2839aa951c08105de082823393c04a8a03abaa20e3b1500b20569791183be270192707f1a15805380f8216821c617442da9e40521bfb689c609204100622f1fa8148307c9216083942a9d813716108b727c2d99682072600f04e38519b313726b826c3a0f9257470747c04d08beec5e91d5aee8660000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix065 : List Nat := decodeFix 25 39 1406169971 0x2a8c0e1b0378810d2c80903670a80193cd1dc3241018f30259bd56030242894520a488753234883b602409b12a02552a32f4048db803324dae60bf01505780b4abc9542763580f4c6ed7995206290c00d480b96701401989b004c0e1d201c61f316000985f18d360c35045e0748acb61e95030b2e40e09d3511e9d094e2c035a015ff300456c12a0c9e34286d1ac23b1c60f0c6616988e0c468183a315b36d18205f88f82bc08356e1c61fe6650c4610219e20427744e13905208064b98182d0b8d1d58ee92a0e007182ff1231b34a6195dca09300b93286788c3cd004e0a9ee9b0b09a49940ea0d4f0642a10de01845d01a47e32011ca47071e083bb65c410a8520668fd9b730a827e0e0025aab87dc2703b43600da10274589e42580a0ac616f5545581d4a5a00e43ee7049e813105008f33c5c113d1b16050bf11d29144ce2345960fc25ebb7f21418aa7e09dc614de4c71950ae07f8032b0507906daf1035d1008b2ab40598300132000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix066 : List Nat := decodeFix 25 40 1587793226 0x38c3d802806c100f72e3403046580d08353298332af9308c960d944f53c6f85271bc21f910d518897a8a138861d9e20b849335811cd7e49e455458eed81c51dd38446215565701700121d1998405d7a1c4426836253889fa7c0b004da3c2652c3b61092202ba0a10c260a3b074501e0f276c4438f206143ea40954bae885472a9347a159109c2ed812b1316f71ee37e4651a58227859854b5d0121a1c952ecca009d0a783a817991c11b27ba2792ef9bf67902e1396a2041432bbba2f0bc00ec07342f0df73b887e30401204ed771b20442dc809b2ebea05387aacf51cc2198d3e9e52f480c784cb955bb14043700404403187e00130942885171a0d55a8407b234012604a12db084c28aa0b20a5f10e7981f6770044869b7b57b204aea87650179add394e580378b80f2c941d40e9d8e04181871342887cba383d203d638c0208909502ea1325ca2be3116ca04d4597ff3b08fecab62e26984da23a090a12c1141927200f40faf4804174a0dde058189ecc0254000000 ++ decodeFix 1 1 1787912915 0x33e0d99c605b2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix067 : List Nat := decodeFix 25 40 1798081931 0x4704833401018f1f896c00810a4c1069a38a280a13af0a85282a5d5a4cc1295a4023005a89a15c9d034e297ccd55ad458a388543628a37f4d1b06acc780d63c7a014a050b89e14a201a0ee19c331a460270787d4105052613c07480d5768f3111d41033e4200fa95808fec801fa196c3e0082bd3c4132836fe1c230db050863e923666eae0c1c3803145faa142542ad0f3016803049207c154ce403cdba48628885b73141db8c6d6093e2a1eae897f0e3c1dba833ac650cfc214d82a7c931d841819b1543e1b37ff31536682b01d1751da12001600becb63c089369c381a783dd705c3f08da1bad69cf8c641073054039a1e6f7c1426fb0b0b4f0c26220128200460a9a470ed71ac24a3da0eac1281d2d184d0a78259092bcbd2a36e800888b11978eca23ef4980b7a4421198580bcadc02b0fd1a4e660442a7c1a10f6b3d0556cfe2bb64da1afcc2584581dc1b5ac3410d26cb29ad80c190349e91c01b625c06482e8fc02e05130a81435d900602835b11f0a26000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix068 : List Nat := decodeFix 25 40 2024150840 0xab86091502e40817098ac05808ec1d695b52e45622060c8bc94b005ec600f9409064ec8eb364ac987c2a25087731b4da09189bc0a404336c91b065b61008f96563ec0a13b051098c14b91777811e8e8023c5d8a3c9593171540da8550bcebf0b587e045994cafa58ceb5a1a094632dcd286019d8f203b832b698698b0b9281a0ae155605516a96204e135cf131402330801032fed72c5600e49fe06d883d462be85972a019aa2eef063b0f5c14823102b4af55a146574006d800e8830052b4b612f22bbe38c187065a02b6115e12c2d09c068042d87e857cd65011591ea80950c72a043d14c0614223c62508e010283008209940a710e96086d100e67053a0af905047c14af721547b185002703669661e05229ac04907b71a0090e04e086d011eff2586217c4b096437c3b92c83819600df064dc521481c88ec0541dca54c0103730b01132f5ede3fc348dee1046641f1396ca7e970538812d134fe034712c0bc29583012a070e4402f80a4f253b6207c8100da000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix069 : List Nat := decodeFix 25 40 2290531253 0x5023ed660bc98368b36114bc02c7b605a3499e70e9d32008b01bdc25384cfac30a56e4b0640c42773200510d9437d0682962e400b60ee79687088e95809a0114872b20d768102a4d0140faf0a9d89827b8282ea761097796c19d01438513e0aaacb84c838600bd3b4e5a1528387e722a42c72709429380a0644f30c861643e62794c5c73163b62096f211a5ca2a10322b044c58b7fe140b5200c4dc40345f6018e583e81ec303fcc2160bce8a011a1af407d440e58cb028c8c0715a0868d21c12d4c0be8c9c02724fc0800341a9c6e093c2b009e1e1f2923e1825e704f805514612889f094382c1bc10e280ea525c5ec24e2742d034ae8707e745c12db1e2ba59b0f06f30c750a806d400009d12afacee0c3d83c2011c8c5ad8f11c32d843452af8c8ca45c93f0c64062c222f8355066002201dcc2278904a5817a0bdb4268d123ac786828c4c7242a913430050032caed9e41ce55e0ce43a0bfc180431ae80e08457af40a28dac78820186841be254c5dd2936000000 ++ decodeFix 1 1 2553754187 0x50c3bf28710e6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix070 : List Nat := decodeFix 24 40 2589423275 0x89cc4402a0ca181d70d580db35184b3120252200c3a2b01b051acc2497223e4d071f0976e3954458c2c076c8a615c0903aa4f01aa3f40a18b0425c500444aa45e83d4b660498e62dec8e19421214807c46b5b027c22e201900e377c074307b50122f203aacea5b514496190218e8f5560b2e01221580685981412c29c056b0dc3c88d445a2561e04ea4af5d9321ee48a7d00bd421b038380403161dd9de490ff33c812300ff8485455b0ac0df012eb9a7251774e914b07f5cc028318ab204c46d3110ca1be86386be1f2a3eb3855186c1a647da092823a732f10230358d78dc586bca04fc09c09c803d82c306149456e16bcf2042e5834996414b804276180261a1fc05e4323114044cc18504f60d4e9606251390950504a727e22382475cc1b09f04383ba00b9282e540d0161c602a24c01419b03583a740e198a720039029a1500ce9ca30d8d6983cc151818b1834c94e0ccc67daf26c22ac708a093722f49702199740e9802c7618b0472d70059000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def primes : List (Nat × Nat) := [(3,0),(7,0),(11,0),(13,0),(17,14),(19,1),(23,16),(29,20),(31,23),(37,31),(41,37),(43,6),(47,28),(53,50),(59,49),(61,48),(67,39),(71,44),(73,22),(79,1),(83,72),(89,58),(97,24),(101,86),(103,58),(107,46),(109,20),(113,40),(127,79)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row046 := decodeRows primes 0x630c49480a89284082198044680003ae85080a142ac83bdac1883c2585260020000041000000000011000054901200041001a2a60008c8c44ea11128038510104818b810980f01224218c4101811e1008592630cf88a965c940109974a89d4005520404602004c208410180a00440435a841a203098c8085800f2a88c00c0a00a0e181ac3623158003211498010e899452300148c200ba2180b808a8194935a669b0211b510a84008c0e204a0825088160b0835d620e8fb949c10801936091968807a2243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals046 : List Nat := [169014533,169410887,175433165,178564370,178699790]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w046 : Window := ⟨167772160,179055923,8,row046.1,row046.2,vals046,7966,8463,AtlasPacked.projected data42⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked046 : (fix046).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band046 : Interval 167772160 179055923 := by
  apply certified w046 early high geom42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked046
  have eq : (fix046).map LowResiduals.number = vals046 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row047 := decodeRows primes 0x301224318d4101819e100ad92630cec08965c940108974189d4485520404632004c208410182a00c40437a841a6030b8c8085800f2a88c06e4a000089008c3403058003211418850e899556300148c280ba2380b888ac196935a769f0611b512a84408c0e214a5825288362b0835d620e8fb949c108839368c0060806a4243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals047 : List Nat := [179136044,179136704,179730092,180862454,181255280,181834949,181853873,182816357,183496388,183667886,183749429,183813002,183984215,187069739,187923293,188482292,188826809,188963651,191125790,192010646,192251978,192523886,192748922,194853629,194957045,196246088,196324046,196497194,197301569,198155513,198588899,198954212,199098818,199618106,199803896,200677661,201145145,201290528,201667751,201718424]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w047 : Window := ⟨179055923,202095203,9,row047.1,row047.2,vals047,8463,8991,AtlasPacked.projected data43⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked047 : (fix047).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band047 : Interval 179055923 202095203 := by
  apply certified w047 early high geom43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked047
  have eq : (fix047).map LowResiduals.number = vals047 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row048 := decodeRows primes 0x80e4481145a880089c40317849749012b0241e01aaa60008c8e4ceb51128038d10305c5aba90980c000000000000000000000000100854801048840149910080b4585720404632004c21c41200c00000801080010000008c0984200512080264ca0084a9008c3403050081210498858e89955e320149c280ba2380b888ac196bf5a708d0410b112400408c0eb14a5aa70b0260308211620e8fb949c01882136cc0860846a4243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals048 : List Nat := [202694348,202861739,202877867,203495003,204482924,204893750,205762433,207481013,209030561,209257310,209973272,210415721,211151015,213612908,213896198,214031876,216067850,216803879,217712402,219094277,220182350,220676003,221150240,221697215,221870204,222777956,223231487,223479149,224310719,226141151,226170899,226194083,226715891,227322842,227396816,227437325,227446865,227522837,227600579]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w048 : Window := ⟨202095203,228101760,9,row048.1,row048.2,vals048,8991,9552,AtlasPacked.projected data44⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked048 : (fix048).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band048 : Interval 202095203 228101760 := by
  apply certified w048 early high geom44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked048
  have eq : (fix048).map LowResiduals.number = vals048 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row049 := decodeRows primes 0x1a100020180087024508280982b00014118c4001409201a030a71085c801148840149930080b658772040d632004c21c41210c20040d011a0010483008c0985200712080274ca0084a9858c3523878083219498858e899f5e328149c280ba27c0b0088c1843700748d0610b51240440cc0eb14a5a2d2b0260308219620e8fb9498010800364c5970847a6243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals049 : List Nat := [228589370,229572731,229822862,229867844,230305367,230659613,232243412,234300764,236361872,239644466,240181562,242665979,243141299,244246313,244356254,244437191,244987130,245817470,246161723,247265615,248363033,248377853,248882510,248894249,249123803,249726977,250752017,251707718,253099313,253878389,253944248,254155982,254870927,255018230,255147041,255192584,255285656,255869525,255891326,257015729]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w049 : Window := ⟨228101760,257505503,10,row049.1,row049.2,vals049,9552,10149,AtlasPacked.projected data45⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked049 : (fix049).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band049 : Interval 228101760 257505503 := by
  apply certified w049 early high geom45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked049
  have eq : (fix049).map LowResiduals.number = vals049 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row050 := decodeRows primes 0x1a5000601800870e450a280982b00056118c4001419241a031a71085c801748840149d34880b0000000000000000000000214ca0240d011a041048302cc898520473288c274ca0084a901ac34a397808b219498a58e8bbe5e1283488080820101b008cc194bf12769f0611b512404c00c0489004aa72b1260b08219620e8fb9498010828364d5970846a6243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals050 : List Nat := [257653538,257832776,257875910,258448823,258562433,258646061,258768002,260215139,260863223,264462872,265068554,266748128,268363079,269708372,270045515,270991082,272320799,272451149,273290663,273908819,275389670,275747981,276708353,277671182,278553284,278631953,278938718,279302438,279793292,280143356,281305901,284199407,284637986,284850536,285073577,286019093,286682756,287265380,288186986]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w050 : Window := ⟨257505503,290682723,10,row050.1,row050.2,vals050,10149,10783,AtlasPacked.projected data46⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked050 : (fix050).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band050 : Interval 257505503 290682723 := by
  apply certified w050 early high geom46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked050
  have eq : (fix050).map LowResiduals.number = vals050 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row051 := decodeRows primes 0xc4010e4309a002a06085844812fb5002601800a70f450a280982f00256118c4101419341a239a620cd8028000800101914a0802283420004210a048a106da14ca02c0d833a0410483008c8985a0473228c2760000000000000000008002239490210803875e1283588080b20181b088cc194bf52779f0611b512c24c00c04b9004ba60a1122000351620e8fb949c110838b64d5970846a6243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals051 : List Nat := [290914256,291278906,292374890,293465651,293845991,295336715,295389482,295665926,296837033,297491882,298531529,298574015,303679001,304788416,307776584,307856558,308043734,308938262,311033189,311313242,312083495,312295448,312355013,312938141,312988895,313043477,313798721,315625901,316212374,317116343,317148149,317644346,317998739,318500075,322267787,322478327,323690447,324108794,324776930,328026554]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w051 : Window := ⟨290682723,328099840,10,row051.1,row051.2,vals051,10783,11456,AtlasPacked.projected data47⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked051 : (fix051).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band051 : Interval 290682723 328099840 := by
  apply certified w051 early high geom47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked051
  have eq : (fix051).map LowResiduals.number = vals051 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row052 := decodeRows primes 0x2011a0a0424021adb40102db5052712c448214d8880a58c00b15a4eac4012e4349a002a0608584cc52e110106020c000060510a009224012402101080144104080f82720cd8868000800101914b89626836200446b2a048a126da1cca02c4d83ba8c5269342cc8985a04f32a8c37e480080a1c5cc23a0068002239490358a03860000000000000000002008400149e12739a02118502400000000000000000b1162000351620e8fb949c118839b64d105884406243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals052 : List Nat := [328141292,328514741,329495675,330580325,331620074,331664525,332765744,333033398,334147511,335532986,335738483,336390416,336868625,340819229,340868426,342295271,343944533,344367308,344659688,345676796,345853349,347195249,347276900,347742950,351442919,352526534,352630787,353624078,355960589,359330879,359666459,360223463,361123604,361786070,363061319,364219826,364726862,365514473,368075678,369178673]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w052 : Window := ⟨328099840,370393960,10,row052.1,row052.2,vals052,11456,12172,AtlasPacked.projected data48⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked052 : (fix052).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band052 : Interval 328099840 370393960 := by
  apply certified w052 early high geom48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked052
  have eq : (fix052).map LowResiduals.number = vals052 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row053 := decodeRows primes 0x1004420310d088088144081000b0c900250149e041820000884800911110e030c024160510a809264012442101880144164082f82720cd8869204900141934b89667877200446b2a04aa126da1cca02c4dcb3a8c7049342c9898480400288420ec80082a1c5cc23a00780822394b0358a0b875e129358c281ba07c02008641149e12779a0611851240000cc0c230041020b136200035d620e8fb949c05a839b64c000000000243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals053 : List Nat := [370730852,371926838,373248599,373667423,373736681,374291825,374611421,379764383,381054221,383675675,384805475,385772957,385942868,388876757,389710760,390331940,391210466,391306688,391575623,393549362,393943559,395771099,396756869,397636718,398702852,400210739,401180279,402901691,403488500,403991558,404121272,405289712,406031909,406990022,407459552,410678630,412070444,412437980,412770188,417182915]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w053 : Window := ⟨370393960,418091560,10,row053.1,row053.2,vals053,12172,12932,AtlasPacked.projected data49⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked053 : (fix053).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band053 : Interval 370393960 418091560 := by
  apply certified w053 early high geom49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked053
  have eq : (fix053).map LowResiduals.number = vals053 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row054 := decodeRows primes 0x1006420318d0880891440a1000b0c900250349e0418a0001884808811110e030d001170510a809a24012562105880164965182f82730cf8869304900141934b897678772004c6b2a04ee1a6da18a20284008b88c1268243c98984a0422288420ec800a6a9c5ec27a387808a2394b8358a0bb61a021051c081b0048028086c1149e1a771e041180122a480cc0c230251032b93620003dd620e8fb949c10a019b6cc000000000243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals054 : List Nat := [420798779,421443734,421498985,422766563,423647234,425552396,426182195,430331648,431147888,431337422,431432384,433344992,436570517,436862072,437609807,439554923,441282350,441378233,442513850,442905062,443275247,445453748,445510049,445928453,448441145,449889137,454539104,455806412,459699116,460573409,464670491,464718425,465648545,465926015,466885064,467461433,467755550,468117779,469037315,469328060]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w054 : Window := ⟨418091560,471969000,11,row054.1,row054.2,vals054,12932,13740,AtlasPacked.projected data50⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked054 : (fix054).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band054 : Interval 418091560 471969000 := by
  apply certified w054 early high geom50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked054
  have eq : (fix054).map LowResiduals.number = vals054 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row055 := decodeRows primes 0x1127428318d0888891c40b1100f9c910250349e041aa0001884c0ab35110e030d0251f0593a809a6401256218d8901649655aaf92730cf88e9714940141934b89f4687600108682004a4122c218ea0284888f88c5268243cd8984a04e3aa8425e8800a409c5a0050104808a001038148289b01a121151c081b8048118000c0069a1011070401811008480cc0c2b0253032b93621083dd620e8fb949c15a839b6cc000000000243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals055 : List Nat := [475609067,479806442,481205216,481435727,481732058,487282637,488825321,489359594,490613177,494936258,496430135,496563623,496627493,498778187,500326634,501733010,502760351,503839199,505944185,506420462,510956561,512348405,512606132,513922187,514052108,514955282,516727613,517613024,518476514,519703931,520114523,521802521,524704472,524838716,525992330,528189863,529218839,531582287,531777482,531857588]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w055 : Window := ⟨471969000,532754010,11,row055.1,row055.2,vals055,13740,14598,AtlasPacked.projected data51⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked055 : (fix055).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band055 : Interval 471969000 532754010 := by
  apply certified w055 early high geom51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked055
  have eq : (fix055).map LowResiduals.number = vals055 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row056 := decodeRows primes 0x112f468318d0888891c60b1500fbc9502d8349e043aa608588cc1afb5110e038d0251fc5bba809a6701276318d8901649655aaf9a7208680e1600840009020988766876001086a2004ac162ca18ea02c4dc8f88c7a69241018801000e1228024e8800a609c5a0250186808a021038148689b716329351828128260118000c0969b1017070401a11008480cc0e3b4a5b830b93623081d1620e8fb949800000000015178047a6243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals056 : List Nat := [533685392,536845202,540051146,544395329,546945089,547329659,547346861,550565024,550906436,553919537,553929164,554600693,555084584,555222797,555241550,555890165,555942866,556241045,557750693,558523898,559823042,560200952,560907086,563729042,564313067,566165507,570520781,571175237,571604654,578078702,579180962,581304782,582064541,582535469,583092893,584507072,586544177,594244052,596772797,598326767,601365914]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w056 : Window := ⟨532754010,601400250,11,row056.1,row056.2,vals056,14598,15510,AtlasPacked.projected data52⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked056 : (fix056).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band056 : Interval 532754010 601400250 := by
  apply certified w056 early high geom52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked056
  have eq : (fix056).map LowResiduals.number = vals056 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row057 := decodeRows primes 0x11a02140c8a3bcbc0883c2d851792f468318da888a91c60b1504fbc950270349e05baa208188ce1afa4000e008d124050199280804601262208841006492158a9025208e80e1644940009120988766877205086a2004ac162d8106a0000cc0b0885808241018801000f32a8024e8800a689c5a02503878080008000a000001046121241828100220118008c0969b18570f0401a510ea480cc0ebb4a5b8b0a93622081dd620e8fb949801a838b6cc000000000243a8f6dd0c617650facf50d99d25c37625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals057 : List Nat := [603002384,603242789,611269475,611587520,613189748,613746857,614408804,618057659,618335702,619638281,619873889,622959599,624624311,624962753,627721841,627758855,633515375,634871408,635587907,639280472,639980339,640947218,641624531,643390676,647979734,650676386,653657846,654348749,654711704,657742979,658106888,658475414,658662002,659113145,659259620,660651302,663777656,667654487,670085972]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w057 : Window := ⟨601400250,671088640,11,row057.1,row057.2,vals057,15510,16479,AtlasPacked.projected data53⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked057 : (fix057).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band057 : Interval 601400250 671088640 := by
  apply certified w057 early high geom53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked057
  have eq : (fix057).map LowResiduals.number = vals057 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row058 := decodeRows primes 0x11a02140c8a3bcbc0883c2d851792f468318da888a91c60b1504fbc950270349e05baa208188ce1afa4000e008d124050199280804601262208841006492158a9025208e80e1644940009120988766877205086a2004ac162d8106a0000cc0b0885808241018801000f32a8024e8800a689c5a02503878080008000a000001046121241828100220118008c0969b18570f0401a510ea480cc0ebb4a5baf0a93622081dd620e8fb949801a838b6cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals058 : List Nat := [671917304,675402569,677390387]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w058 : Window := ⟨671088640,678893603,8,row058.1,row058.2,vals058,15510,16479,AtlasPacked.projected data53⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked058 : (fix058).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band058 : Interval 671088640 678893603 := by
  apply certified w058 early high geom53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked058
  have eq : (fix058).map LowResiduals.number = vals058 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row059 := decodeRows primes 0x851a0b142e8a3bdbc1883dad851782546830802808881c4000704c849402d8349001b80608400804abb5112e028d1250581bba90804601262208d4101659e158a9925308e80e164c940109124989760850205080200042c140d8106a0000cc3f8885808241058881000f3aa8424ec20024c0c0000281868080208018b008413656321241c2810022013800ac0969b18778f0411b510ea480cc0ebb4a5bae000000000001620e8fb949c15a839b6cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals059 : List Nat := [684687776,687218222,688517399,690216812,696193937,697518509,705342809,706985177,708320819,708523217,709754054,712241021,717518720,718464458,719622143,724297976,726479570,726792050,728670770,729601931,729693743,729782777,730732649,731679464,731891240,740580356,741551687,742036760,742548740,742724342,742990166,746667920,748411289,750582842,753683213,754476161,758379905,760165772,761550422,764454260]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w059 : Window := ⟨678893603,766325160,11,row059.1,row059.2,vals059,16479,17508,AtlasPacked.projected data54⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked059 : (fix059).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band059 : Interval 678893603 766325160 := by
  apply certified w059 early high geom54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked059
  have eq : (fix059).map LowResiduals.number = vals059 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row060 := decodeRows primes 0x49402d8349001ba860840c844abb5112e038d1250585bba90984e01266208c4101659e158ad927308e80e964c940109974989f60851205084220042c144d8186a0040cc3f88c582824b800801004020284128c20024c1c0880281868081208018b108493656321251c2811a2281b800ac0969b5a669f0611b510ea480cc0ebb4a5baf0b9362b083dd620e8fb949c15a839b6cd504084321243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals060 : List Nat := [768140942,770840744,771952778,772723961,779103089,788438297,790581713,790678271,791195921,801531299,804127616,804302648,809578724,813099653,813452456,814350920,820818281,823235828,824704484,832384331,834814340,834866966,834964370,841581659,843339467,844422785,845486540,847766750,849205187,849402629,850009016,855394823,855989507,856958693,857593886,860351039,860551898,862827338,863856824,863990669]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w060 : Window := ⟨766325160,865086010,11,row060.1,row060.2,vals060,17508,18602,AtlasPacked.projected data55⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked060 : (fix060).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band060 : Interval 766325160 865086010 := by
  apply certified w060 early high geom55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked060
  have eq : (fix060).map LowResiduals.number = vals060 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row061 := decodeRows primes 0x182f46830c128888c1c6031784ffcd412d8349a01baa60858c8c5efb5112e038d1250581bba90984c0000200008000040104802000104f08c8204800108034380b608552050c6220046c144d818220200482008c2a4114b880805004420284168ca0024c1c0881681878081228438b18ec9be5e321351c2813a27c198086c0121502358904119410ea0c0cc0ebb4a5baf099362b083cd620e8fb949c050039a2c95060843a1243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals061 : List Nat := [865273727,869397317,870172067,870467054,870579344,872007824,880618793,884012489,885758330,886208186,888667349,891413210,904949642,905159384,905308700,907622273,907760864,913236530,914078483,923697134,924590378,925235243,931102574,936312695,939944696,940493417,944572709,949921520,950920526,951906338,955510202,958853066,959613674,961165334,961195475,962034785,967880114,972557969,973157477,974465894]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w061 : Window := ⟨865086010,976539240,12,row061.1,row061.2,vals061,18602,19764,AtlasPacked.projected data56⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked061 : (fix061).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band061 : Interval 865086010 976539240 := by
  apply certified w061 early high geom56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked061
  have eq : (fix061).map LowResiduals.number = vals061 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row062 := decodeRows primes 0x851a091022ca3b89809825b9853782f46831c1a888889c4031784df000000000000000000000000001340108018900201c4a2a90900e002263185c000448914a03921104f08c8244800149134380b44001200416000006e1620018220200582128c2a4114b8c0805204422284168ca0024c1c08c36838780812384b8b50ec9bf5e321359c2813a23c19808ec112350a758d0411b512ea0c0cc0ebb4a5baf0b9362b083cd620e8fb9498050019a08d5060843a5243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals062 : List Nat := [978074030,978980987,981201062,984350243,985751594,991237025,993513068,995208002,1001018336,1007440184,1009320062,1014725792,1019674472,1021233134,1025599781,1026659996,1028273531,1031144480,1034718827,1035213254,1039809647,1039979069,1045044773,1054323632,1059692279,1060456484,1063199198,1064828243,1066913675,1069192253,1069921478,1077073853,1077273326,1077485120,1079134418,1090150115,1092488876,1096925147,1097012915,1102358696]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w062 : Window := ⟨976539240,1102395003,12,row062.1,row062.2,vals062,19764,20999,AtlasPacked.projected data57⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked062 : (fix062).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band062 : Interval 976539240 1102395003 := by
  apply certified w062 early high geom57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked062
  have eq : (fix062).map LowResiduals.number = vals062 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row063 := decodeRows primes 0x82b44830890080858460000843ecd4123c000a019202001844c18d340108018900601c5aaa90982f002263185c000448b14a039a600000000000000000000000044821200416100006e1621018e202005821a8c2a4134b8c090520452228436cca00a6e9c0ec36a38780832384b8b58ec9be5a321319c0809825419888ec196bf1a759d0611b512ea0c0cc0ebb4a5baf239262b08245620e8fb9498050819a48d5968847a5243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals063 : List Nat := [1102609826,1113601904,1118437253,1135667972,1141214072,1141375868,1148585954,1152808214,1154141558,1155017603,1161123323,1161172295,1161586256,1162048898,1162675733,1163802386,1164367034,1169260934,1169507237,1173649307,1177065437,1180715300,1180971515,1181657837,1195216340,1202912882,1206203147,1207639793,1209015869,1213814159,1222062740,1225433207,1231661450,1232180813,1232629001,1237764911,1237861397,1240078241,1242334508]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w063 : Window := ⟨1102395003,1244451803,12,row063.1,row063.2,vals063,20999,22311,AtlasPacked.projected data58⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked063 : (fix063).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band063 : Interval 1102395003 1244451803 := by
  apply certified w063 early high geom58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked063
  have eq : (fix063).map LowResiduals.number = vals063 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row064 := decodeRows primes 0x63b82900068ba14982398054c8d1ab6804000304248a321941981da1812282b4483089808085846090184becd4123c208a01ba06001844c18c000028000500010800101000430022000848000a11711a040010047804001c140048c20880c44835200416108006e1621a1ce20200d8b5a8c7a4134b8d0985a0473a28c37c400026a8006c26a10380022300b8b00609ac5e321319c0809a2341b888ec196bf1a759d06109500ea0c0cc0ebb4a5baf039200900055620e8fb949c150819b6cd012804705243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals064 : List Nat := [1254368264,1256660921,1260465995,1264193681,1266799466,1267737620,1270825916,1278161246,1286688191,1299401255,1299755936,1302381134,1303453742,1303674521,1312610318,1313019398,1321484621,1326136457,1329854909,1331275619,1332466952,1341289442,1343047067,1343970920,1354151522,1359900743,1363874900,1365149558,1372272107,1374780179,1376146319,1376734721,1379377772,1382161868,1386545522,1387524995,1388592917,1390049810,1397121449,1401046250]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w064 : Window := ⟨1244451803,1404817563,12,row064.1,row064.2,vals064,22311,23705,AtlasPacked.projected data59⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked064 : (fix064).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band064 : Interval 1244451803 1404817563 := by
  apply certified w064 early high geom59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked064
  have eq : (fix064).map LowResiduals.number = vals064 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row065 := decodeRows primes 0x62024068040f204000018010c0c1aa2604020b04248a3a1941981da1812702144820c9a800859420b07a49b0c510e0240800a222004004248114002e018508014c40901008470026001848000a11751a0482120c7804001c140148c24a80c478752054d630a006e166da1cea0240d8b7a8c7a49301058885a0441808c10cc80026e9c5ec36a19380022394b8b10609ac0000000000000000013888e4114be1a759d0611b500ea0c0cc0ebb4a5baf0b9222900055620e8fb949c05a839b6cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals065 : List Nat := [1406169971,1408271576,1409102060,1412290526,1418498909,1422321029,1435892873,1437954059,1439458655,1441575914,1452774881,1461085082,1461624656,1461839948,1465328741,1470897074,1471655642,1474040384,1481733626,1484421629,1485478811,1486554743,1492243499,1495588727,1499006948,1499187146,1506843665,1512503072,1518735347,1520585267,1520775119,1524407195,1525147223,1525566194,1530448775,1534883096,1564068635,1572040403,1572316037]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w065 : Window := ⟨1404817563,1585836490,12,row065.1,row065.2,vals065,23705,25186,AtlasPacked.projected data60⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked065 : (fix065).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band065 : Interval 1404817563 1585836490 := by
  apply certified w065 early high geom60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked065
  have eq : (fix065).map LowResiduals.number = vals065 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row066 := decodeRows primes 0x62826168040f204000118010c8c1aaa404000a100a88001880001095c12602504021c0a80005942010600390c512e0341a00a222004004248115002e018d08014c4090101a470026001848001a51751a0e82120c7806801c940148d24a80c678752054d630a04ee166d80460028050b688c704804b458885a0471808c30cca0026a9c4ec37a39380022394b8b58ecbaf5e3293094080aa07413888ec114be1a779d0611b510ea0c0cc0ebb4a5baf0b9222900355620e8fb949c05a81992cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals066 : List Nat := [1587793226,1597499654,1604093318,1625861207,1631726666,1634236382,1635242177,1636043099,1637037551,1637230922,1638962999,1644400574,1644703979,1648118678,1648930190,1655003243,1656677801,1662804713,1664096453,1665638336,1668963194,1689405548,1695591644,1700480066,1702739099,1705241225,1710295310,1712347922,1729248260,1729605656,1730877704,1732139705,1732213898,1736123282,1759163915,1762370300,1764439049,1766218919,1767090509,1775510756,1787912915]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w066 : Window := ⟨1585836490,1790244000,12,row066.1,row066.2,vals066,25186,26760,AtlasPacked.projected data61⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked066 : (fix066).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band066 : Interval 1585836490 1790244000 := by
  apply certified w066 early high geom61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked066
  have eq : (fix066).map LowResiduals.number = vals066 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row067 := decodeRows primes 0x62a26968040f286000398010c8c1aaa4000000000000000000000000000102504021c1a80005946091600398c512f0341a00aa22004084a48115002e038d08014c509a101a670126021858001e51751a0f82320cf88e815c940149d74a89c0104200540600204c61669814e002c050b688c726804b4d8885a0471a88c33cca00a6a9c5ec37a39780802294b8858ec22f5e329309c081aa07c0a8886c1949e1a6092000035128a000cc0ebb4a5baf2b9362b00355620e8fb949c15a839b6cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals067 : List Nat := [1798081931,1810345367,1811108231,1819604603,1832400776,1853593376,1857635348,1865929019,1870393940,1872699761,1875103904,1875710345,1880367200,1881959588,1890846851,1902702665,1910582816,1912145804,1912850432,1927049759,1929232289,1931098076,1934355806,1948848527,1949046305,1961585225,1966359524,1968161522,1969827632,1978478885,1978697471,1982645663,1982752397,1990679183,1993357922,2000086328,2000457170,2006009990,2012883728,2020812635]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w067 : Window := ⟨1790244000,2020946560,13,row067.1,row067.2,vals067,26760,28432,AtlasPacked.projected data62⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked067 : (fix067).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band067 : Interval 1790244000 2020946560 := by
  apply certified w067 early high geom62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked067
  have eq : (fix067).map LowResiduals.number = vals067 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row068 := decodeRows primes 0x41a0a100e8a00998000189dc13702544021c5a8808d94609160039cc512f0341e05ba220050c4a5c935112e038d1801ec539a109a6f012743185c901e51f51a2f82730cfc8e935c940149d74a89c0706600540680204c61669a1ce0028454bfa8c726924bcd8985a0473a88c31eca00a6a941e437a39080812294b8858ecbaf5e329349c081ba07c008808c10085526192040035128a080cc0ebb4a5bae2b8340a00111620e8fb949800000000015978846a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals068 : List Nat := [2024150840,2025502082,2036340290,2036956892,2043518447,2049727403,2057536766,2060841767,2064496352,2066847428,2068869932,2070652895,2072008529,2072126513,2072660609,2073782450,2074392953,2092206632,2096759411,2114969999,2140139543,2140494197,2149651766,2153971559,2170672787,2177725625,2189806097,2191467869,2194801199,2214303779,2215697174,2218762292,2220120395,2239825352,2240926586,2244832340,2257999754,2267830343,2273520896,2277762380]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w068 : Window := ⟨2020946560,2281459203,13,row068.1,row068.2,vals068,28432,30209,AtlasPacked.projected data63⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked068 : (fix068).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band068 : Interval 2020946560 2281459203 := by
  apply certified w068 early high geom63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked068
  have eq : (fix068).map LowResiduals.number = vals068 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row069 := decodeRows primes 0x23104120080bc928021110448801282c041a0a140eca28dbc11838bdc13712f46031cda880ad9c60b1684bfcd512f0349e05baa20058c4e5cb35112e038d0811fc51ba909a66012121100c901e10b10aa0807004288e9358000149144888600000000000000000000000000000000000000000004b4d8985804f2aa8437eca00a6e9c5ec37a397808b2394b8958ecbbe000000000000000001a8808c1048d52779f0611b512aa4c0cc0ebb4a5baf2b9362b0019d620e8fb949c15a839b6cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals069 : List Nat := [2290531253,2293730360,2294868725,2296770803,2300099552,2318488772,2321596877,2338435118,2338839632,2349677417,2357161172,2366162090,2382090527,2391233402,2400902474,2401811921,2402160407,2406108521,2406962192,2413278038,2422454891,2425987706,2438635946,2438743205,2444557475,2448896348,2459272307,2459600789,2467887551,2475276758,2475608042,2476924733,2490561356,2490702938,2516112959,2523232253,2538219617,2538447845,2539925771,2552620388,2553754187]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w069 : Window := ⟨2281459203,2575543523,13,row069.1,row069.2,vals069,30209,32097,AtlasPacked.projected data64⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked069 : (fix069).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band069 : Interval 2281459203 2575543523 := by
  apply certified w069 early high geom64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked069
  have eq : (fix069).map LowResiduals.number = vals069 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row070 := decodeRows primes 0x40040000001102000000112f46831cda880ad9c60b1684ff415126024860120000810c485e321002e02011241f4438890904a012523100c901e58b55aa480720c288e9358940149d64988f6787600548682204ee166d81ce800c4dcaba8c626934b4d8985804f3aa88378ca00a6e9c5cc37a19200090314080088098e44108059428112058118808c1068f5273970601b5128a4c0cc0ebb4a5bae000000000001620e8fb949c158839a6cc000000001243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals070 : List Nat := [2589423275,2589468803,2593082231,2594783795,2596166219,2600373746,2604625802,2605316282,2605363682,2605961045,2607243242,2610413867,2612125931,2614639088,2624360657,2624520440,2624739791,2626798067,2628840497,2630629493,2631151169,2631461159,2631526571,2640404258,2640452708,2644291361,2645193449,2645300303,2646932804,2647894142,2651530373,2653289285,2656298963,2659088717,2663234030,2665501253,2666121512,2670754865,2671935107,2678256710]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w070 : Window := ⟨2575543523,2684354560,12,row070.1,row070.2,vals070,32097,34103,AtlasPacked.projected data65⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked070 : (fix070).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band070 : Interval 2575543523 2684354560 := by
  apply certified w070 early high geom65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked070
  have eq : (fix070).map LowResiduals.number = vals070 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem full : Interval 167772160 2684354560 :=
  (join (join (join (join band046 (join band047 band048)) (join band049 (join band050 band051))) (join (join band052 (join band053 band054)) (join band055 (join band056 band057)))) (join (join (join band058 (join band059 band060)) (join band061 (join band062 band063))) (join (join band064 (join band065 band066)) (join (join band067 band068) (join band069 band070)))))

end HeptagonalAnnulus.CompactRange.Piece3

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1_H2_R1.H3 := by
  intro n hl hu
  exact HeptagonalAnnulus.two_le_ncard (HeptagonalAnnulus.CompactRange.Piece3.full n (by omega) (by omega))
