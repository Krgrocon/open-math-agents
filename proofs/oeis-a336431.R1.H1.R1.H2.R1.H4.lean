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
private def banksrowPaired37_00 : List PhaseBank := [⟨2,0,6,1,3,18,91620387498⟩,⟨2,0,1,3,9,26,10740367440⟩,⟨2,0,4,2,5,7,34896609540⟩,⟨2,0,8,1,17,23,1179648⟩,⟨2,0,6,3,75,17,138445824⟩,⟨2,0,8,2,79,12,33558528⟩,⟨2,0,4,4,79,21,8404992⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_00 : PairedRange 37 32768 36864 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_01 : List PhaseBank := [⟨2,0,6,1,3,18,91626580650⟩,⟨2,0,4,2,7,7,34896609540⟩,⟨2,0,2,3,15,13,8726316048⟩,⟨2,0,6,2,15,11,33558528⟩,⟨2,0,4,4,71,21,2155888704⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_01 : PairedRange 37 36864 38912 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_02 : List PhaseBank := [⟨2,0,6,1,3,18,91637148330⟩,⟨2,0,9,0,8,2,2852132160⟩,⟨2,0,2,3,13,13,42949672980⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_02 : PairedRange 37 38912 40960 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_03 : List PhaseBank := [⟨2,0,6,1,3,18,91670706858⟩,⟨2,0,4,2,3,7,34896609540⟩,⟨2,0,2,3,5,13,8724153360⟩,⟨2,0,4,4,73,21,2147483712⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_03 : PairedRange 37 40960 45056 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_04 : List PhaseBank := [⟨2,0,6,1,3,18,103079215098⟩,⟨2,0,4,2,9,7,34359738372⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_04 : PairedRange 37 45056 46080 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_05 : List PhaseBank := [⟨2,0,6,1,3,18,103079215098⟩,⟨2,0,4,2,11,7,34359738372⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_05 : PairedRange 37 46080 46592 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_06 : List PhaseBank := [⟨2,0,6,1,3,18,137438953470⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_06 : PairedRange 37 46592 46848 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_07 : List PhaseBank := [⟨2,0,6,1,7,18,137438953470⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_07 : PairedRange 37 46848 47104 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_08 : List PhaseBank := [⟨2,0,4,2,3,7,62069306268⟩,⟨2,0,7,1,15,9,71005406274⟩,⟨2,0,9,0,7,2,67110912⟩,⟨2,0,2,3,11,13,2162688⟩,⟨2,0,6,3,63,17,4294967328⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_08 : PairedRange 37 47104 49152 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_09 : List PhaseBank := [⟨2,0,4,2,3,7,130788783006⟩,⟨2,0,7,1,5,9,2285929536⟩,⟨2,0,2,3,3,13,2162688⟩,⟨2,0,9,0,3,2,67110912⟩,⟨2,0,9,1,17,30,4294967328⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_09 : PairedRange 37 49152 57344 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired37_10 : List PhaseBank := [⟨2,0,2,3,3,13,117196039350⟩,⟨2,0,9,0,3,2,3053460288⟩,⟨2,0,9,1,11,30,17188274184⟩,⟨2,0,2,4,11,10,1179648⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired37_10 : PairedRange 37 57344 65536 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired37_10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired37 : PairedRange 37 32768 65536 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired37_00 rowPaired37_01) (PairedRange.join rowPaired37_02 (PairedRange.join rowPaired37_03 rowPaired37_04))) (PairedRange.join (PairedRange.join rowPaired37_05 (PairedRange.join rowPaired37_06 rowPaired37_07)) (PairedRange.join rowPaired37_08 (PairedRange.join rowPaired37_09 rowPaired37_10))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired37 {n : ℕ} {w : ℤ} (sq : (37:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(37:ℤ) ∣ w) (hn : 2684354560 ≤ n) : TwoPractical n :=
  paired_octave (B:=32768) (by decide) rangesPaired37 ⟨26,(-7),by decide⟩ sq nz (by omega)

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

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_00 : List PhaseBank := [⟨2,0,5,1,3,12,2231424657306581982⟩,⟨2,0,8,0,8,38,72639742771200⟩,⟨2,0,5,2,15,39,2252933754258432⟩,⟨2,0,2,3,17,38,72057594037927968⟩,⟨2,0,8,2,89,43,35184372154368⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_00 : PairedRange 61 32768 33792 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_01 : List PhaseBank := [⟨2,0,5,1,3,12,2231459841678736350⟩,⟨2,0,1,3,9,15,2251837461758976⟩,⟨2,0,8,0,9,38,72636521545728⟩,⟨2,0,3,3,27,19,72058693551652896⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_01 : PairedRange 61 33792 34816 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_02 : List PhaseBank := [⟨2,0,5,1,3,12,2231460975619308510⟩,⟨2,0,3,2,3,34,2322168557896704⟩,⟨2,0,8,0,9,38,2267777335296⟩,⟨2,0,8,1,19,32,3221225472⟩,⟨2,0,4,4,117,8,72057594037927968⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_02 : PairedRange 61 34816 36864 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_03 : List PhaseBank := [⟨2,0,3,2,3,34,1489378293989422410⟩,⟨2,0,3,3,11,19,649793797143939108⟩,⟨2,0,8,0,3,38,144117455853191184⟩,⟨2,0,8,1,27,32,18049582881636480⟩,⟨2,0,9,2,129,52,4503879345504768⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_03 : PairedRange 61 36864 40960 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_04 : List PhaseBank := [⟨2,0,3,2,5,34,541419049916067960⟩,⟨2,0,8,0,3,38,1175459371565580930⟩,⟨2,0,1,3,3,15,578721399951328260⟩,⟨2,0,6,1,5,6,105553116364800⟩,⟨2,0,3,3,15,19,1130297953880064⟩,⟨2,0,6,2,23,50,137455730688⟩,⟨2,0,9,2,117,52,9007199254741248⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_04 : PairedRange 61 40960 49152 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_05 : List PhaseBank := [⟨2,0,1,3,3,15,2152101376934342382⟩,⟨2,0,8,0,3,38,144698006851162128⟩,⟨2,0,4,2,8,17,9042521082626304⟩,⟨2,0,3,3,13,19,1099513724928⟩,⟨2,0,9,2,99,52,4831838208⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_05 : PairedRange 61 49152 53248 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_06 : List PhaseBank := [⟨2,0,1,3,3,15,2152120142219112174⟩,⟨2,0,6,1,3,6,144150509903740944⟩,⟨2,0,6,2,23,50,9572357090840832⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_06 : PairedRange 61 53248 57344 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_07 : List PhaseBank := [⟨2,0,1,3,3,15,2152157671929671406⟩,⟨2,0,4,3,17,40,9570149208166656⟩,⟨2,0,6,1,11,6,144115188075855888⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_07 : PairedRange 61 57344 58368 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_08 : List PhaseBank := [⟨2,0,1,3,3,15,2152720621883096814⟩,⟨2,0,6,1,11,6,144115188075855888⟩,⟨2,0,6,2,35,50,9007199254741248⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_08 : PairedRange 61 58368 59392 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_09 : List PhaseBank := [⟨2,0,6,1,3,6,558992253255934200⟩,⟨2,0,2,3,13,38,1161372350979513858⟩,⟨2,0,9,0,11,19,576470647910432772⟩,⟨2,0,6,2,17,50,9007202475966720⟩,⟨2,0,6,3,69,10,554591846400⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_09 : PairedRange 61 59392 61440 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired61_10 : List PhaseBank := [⟨2,0,6,1,3,6,559001049349218552⟩,⟨2,0,2,3,12,38,1736703358310290950⟩,⟨2,0,9,0,11,19,1126999420569600⟩,⟨2,0,6,2,15,50,9011597301776640⟩,⟨2,0,7,3,105,5,4831838208⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired61_10 : PairedRange 61 61440 65536 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired61_10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired61 : PairedRange 61 32768 65536 :=
  (PairedRange.join (PairedRange.join (PairedRange.join rowPaired61_00 rowPaired61_01) (PairedRange.join rowPaired61_02 (PairedRange.join rowPaired61_03 rowPaired61_04))) (PairedRange.join (PairedRange.join rowPaired61_05 (PairedRange.join rowPaired61_06 rowPaired61_07)) (PairedRange.join rowPaired61_08 (PairedRange.join rowPaired61_09 rowPaired61_10))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired61 {n : ℕ} {w : ℤ} (sq : (61:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(61:ℤ) ∣ w) (hn : 2684354560 ≤ n) : TwoPractical n :=
  paired_octave (B:=32768) (by decide) rangesPaired61 ⟨55,(-9),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.PrimeFormal.Low


set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_00 : List PhaseBank := [⟨2,0,5,1,3,23,126409617879211779510⟩,⟨2,0,5,2,15,18,2595410430162764352⟩,⟨2,0,1,3,11,4,19791284797440⟩,⟨2,0,8,0,11,6,563225368461312⟩,⟨2,0,5,3,61,17,18568341263648610312⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_00 : PairedRange 67 32768 33792 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_01 : List PhaseBank := [⟨2,0,5,1,3,23,126481675473249709494⟩,⟨2,0,1,3,9,4,2630192617830224448⟩,⟨2,0,8,0,11,6,18448432923570208776⟩,⟨2,0,3,2,11,5,140776144109568⟩,⟨2,0,5,3,55,17,13510798882160640⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_01 : PairedRange 67 33792 34816 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_02 : List PhaseBank := [⟨2,0,5,1,3,23,126490753041250741686⟩,⟨2,0,8,0,8,6,20758782006916448328⟩,⟨2,0,1,3,9,4,324276765365113344⟩,⟨2,0,3,2,11,5,140776144109568⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_02 : PairedRange 67 34816 35840 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_03 : List PhaseBank := [⟨2,0,5,1,3,23,126491315991204425142⟩,⟨2,0,8,0,8,6,2311474983253213248⟩,⟨2,0,3,3,27,1,18735132818199806472⟩,⟨2,0,7,3,187,21,36028797018968064⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_03 : PairedRange 67 35840 36864 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_04 : List PhaseBank := [⟨2,0,5,1,3,23,126496945490738802102⟩,⟨2,0,3,2,7,5,2594214161509515840⟩,⟨2,0,1,3,9,4,19791284797440⟩,⟨2,0,8,0,9,6,275414777856⟩,⟨2,0,8,2,89,19,36028797018968064⟩,⟨2,0,4,4,121,47,18446744073709551624⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_04 : PairedRange 67 36864 38912 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_05 : List PhaseBank := [⟨2,0,5,1,3,23,126533132617441607094⟩,⟨2,0,3,2,11,5,2594073424020111936⟩,⟨2,0,8,0,9,6,275414777856⟩,⟨2,0,1,3,11,4,2199090364416⟩,⟨2,0,11,1,109,37,18446744073709551624⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_05 : PairedRange 67 38912 39936 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_06 : List PhaseBank := [⟨2,0,5,1,3,23,126821365192683683766⟩,⟨2,0,8,0,9,6,2305843284628471872⟩,⟨2,0,3,2,11,5,38654705664⟩,⟨2,0,4,4,169,47,18446744073709551624⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_06 : PairedRange 67 39936 40960 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_06) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_07 : List PhaseBank := [⟨2,0,5,1,3,23,129127208201897377782⟩,⟨2,0,3,3,19,1,314069483520⟩,⟨2,0,4,4,139,47,18446744073709551624⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_07 : PairedRange 67 40960 41984 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_07) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_08 : List PhaseBank := [⟨2,0,3,2,7,5,36751607440791701496⟩,⟨2,0,5,1,9,23,110815583152273127430⟩,⟨2,0,1,3,7,4,6597170429952⟩,⟨2,0,8,0,7,6,2251799813750784⟩,⟨2,0,5,2,17,18,4503599627403264⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_08 : PairedRange 67 41984 43008 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_08) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_09 : List PhaseBank := [⟨2,0,3,2,3,5,36751616236901500920⟩,⟨2,0,6,1,12,45,110781802856482695174⟩,⟨2,0,1,3,3,4,1099645845504⟩,⟨2,0,5,2,13,18,4503599627403264⟩,⟨2,0,6,3,87,42,36028797018968064⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_09 : PairedRange 67 43008 45056 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_09) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_10 : List PhaseBank := [⟨2,0,3,2,3,5,36825925906167959544⟩,⟨2,0,1,3,3,4,8246840524800⟩,⟨2,0,6,1,9,45,110689471641512067078⟩,⟨2,0,6,2,19,9,18014398509490176⟩,⟨2,0,9,2,111,43,40532396646371328⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_10 : PairedRange 67 45056 49152 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_10) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_11 : List PhaseBank := [⟨2,0,3,2,3,5,73759951398337748988⟩,⟨2,0,1,3,3,4,3298736209920⟩,⟨2,0,8,1,23,28,73813997892602454018⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_11 : PairedRange 67 49152 51200 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_11) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_12 : List PhaseBank := [⟨2,0,3,2,3,5,147546929892266319870⟩,⟨2,0,8,1,23,28,27022697410093056⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_12 : PairedRange 67 51200 53248 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_12) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_13 : List PhaseBank := [⟨2,0,1,3,3,4,18428870277394874352⟩,⟨2,0,8,0,3,6,18464476997243355144⟩,⟨2,0,4,2,15,36,73787117167619080194⟩,⟨2,0,3,3,17,1,36893488147419103236⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_13 : PairedRange 67 53248 55296 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_13) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_14 : List PhaseBank := [⟨2,0,1,3,3,4,36875755088593829880⟩,⟨2,0,8,0,3,6,17732994400763904⟩,⟨2,0,4,2,12,36,73786976320608010242⟩,⟨2,0,6,1,11,45,38654705664⟩,⟨2,0,6,3,79,42,36893488147419103236⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_14 : PairedRange 67 55296 57344 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_14) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_15 : List PhaseBank := [⟨2,0,1,3,3,4,36884762358715547640⟩,⟨2,0,8,0,3,6,36902213871698149380⟩,⟨2,0,4,3,17,34,73786976359262715906⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_15 : PairedRange 67 57344 61440 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_15) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired67_16 : List PhaseBank := [⟨2,0,1,3,5,4,71765407593051782268⟩,⟨2,0,6,1,3,45,75517486650745815426⟩,⟨2,0,6,2,19,9,2819173617303552⟩,⟨2,0,9,0,11,3,288230376151712256⟩,⟨2,0,5,3,49,17,8796109799424⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired67_16 : PairedRange 67 61440 65536 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired67_16) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired67 : PairedRange 67 32768 65536 :=
  (PairedRange.join (PairedRange.join (PairedRange.join (PairedRange.join rowPaired67_00 rowPaired67_01) (PairedRange.join rowPaired67_02 rowPaired67_03)) (PairedRange.join (PairedRange.join rowPaired67_04 rowPaired67_05) (PairedRange.join rowPaired67_06 rowPaired67_07))) (PairedRange.join (PairedRange.join (PairedRange.join rowPaired67_08 rowPaired67_09) (PairedRange.join rowPaired67_10 rowPaired67_11)) (PairedRange.join (PairedRange.join rowPaired67_12 rowPaired67_13) (PairedRange.join rowPaired67_14 (PairedRange.join rowPaired67_15 rowPaired67_16)))))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired67 {n : ℕ} {w : ℤ} (sq : (67:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(67:ℤ) ∣ w) (hn : 2684354560 ≤ n) : TwoPractical n :=
  paired_octave (B:=32768) (by decide) rangesPaired67 ⟨47,(-7),by decide⟩ sq nz (by omega)

end HeptagonalAnnulus.PrimeFormal.Low

namespace HeptagonalAnnulus.CompactRange.Piece4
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
private theorem good17 : PolicySound (2684354560,37,0xacbc423d3) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,0,13,0,8,17,12,6,0,0,0,14,0,0,0,0,10,0,0,0,1,2,9,11,0,4,0,0,5,18,0,16,0,15,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired37 sq (nz rfl) h)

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
private theorem good20 : PolicySound (2684354560,61,0xdc44760cb5fad3) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,0,13,0,26,17,0,8,0,12,1,23,9,11,10,0,27,0,4,19,0,21,0,0,16,28,0,0,0,0,0,29,24,0,30,5,2,0,0,0,15,0,0,0,18,0,0,0,22,6,25,0,20,14,0,0,0,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired61 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good21 : PolicySound (2684354560,67,0x578ca4d670a06e89f) :=
  policy_of_table (paired:=true) (roots:=[3,7,25,14,13,0,0,17,0,0,0,28,0,23,10,26,0,32,27,0,0,0,0,0,0,2,0,33,0,0,0,0,4,18,30,0,0,22,16,0,1,0,9,11,0,0,24,0,0,19,0,21,0,0,5,20,0,0,0,15,8,29,12,0,31,0,6]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired67 sq (nz rfl) h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def ruleset : List Policy := [(671088640,11,0xb7),(41943040,13,0x1bb),(167772160,17,0x7497),(167772160,19,0x6a1b3),(167772160,23,0x143eb3),(671088640,29,0xe86b0bb),(163840,3,0x3),(671088640,31,0x490ea3db),(10485760,7,0x53),(2684354560,37,0xacbc423d3),(41943040,43,0x2c41d1f7293),(671088640,53,0x66075da52dd7),(2684354560,61,0xdc44760cb5fad3),(2684354560,67,0x578ca4d670a06e89f)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem early : ∀ r ∈ ruleset, PolicySound r := (policy_cons good00 (policy_cons good01 (policy_cons good02 (policy_cons good03 (policy_cons good04 (policy_cons good05 (policy_cons good06 (policy_cons good07 (policy_cons good08 (policy_cons good17 (policy_cons good18 (policy_cons good19 (policy_cons good20 (policy_cons good21 policy_nil))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem high : safeRows [] := by intro r h; simp at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data65 : Nat := 0x400004200021006c034478caaa2aaa2aab2aaa2aa92aacaaaa10344380ca2db54ab55aa55aa55e0688eb0ff807fe03ff0180d11cea22222222aaccccc888aa2222080d8350344b2acb32c8b228aa2c8a2288a2abc030e980d12c3ef7bdef7bdf1c0d11b2ca2c8348b28b2cc348b2c3030ed80d82a72cb28a8a2cb4b2ca4a295030edc0d829f54aaaaaaaaaaaaaa000c0cac70360a4e0781e07c800654c7b692496d97032a61b9ce73de300ca97a8b28a2aaca28b29b03464c0caa77ad2da82b2a901cb040310280d8b52f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom65 : ∀ r ∈ AtlasPacked.projected data65, LocalSafe 32097 34103 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data66 : Nat := 0x157ab55abd5aad5e0688eb0955555a025555548095555560c01870c06896755111111555546646455551110406c1a81a25957559645d5755954559455955e01871606c1301a27859912444511996665991145201874e06c159651651945945965194596181876c06c15356594545165559651594a81876e06c14ffc001ffc0060654c9e0f83e0f9000ca98e8b28aaaaaaa8b29b03464c0caa77ad2bab2b2a901cb040310280d8b52b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom66 : ∀ r ∈ AtlasPacked.projected data66, LocalSafe 34103 36234 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data67 : Nat := 0x3f803ffe00fffc3601a23c5961451454514565965851451515201874206896d566551995765511157475511574a01877606c1781a27ac95555552055555562155555525c06c0301a259d5577445555555999955555744681870406c1a81a2794040201008040581b03859995644511956665991545201874e06c159459455565145945556595281956c06c153ffff800000040ca99ffc007ffc00c0ca993c3f0fc3f20019531eaad556a6c0d1976ca24ca2c832a70310440d8a5ed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom67 : ∀ r ∈ AtlasPacked.projected data67, LocalSafe 36234 38498 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data68 : Nat := 0x1fe03fffc0ffff1b00d11e37edbb6fdbf6fda1034476aa32aa8aaa32aa8aaa22aa88aaaec0d82f0344b5d005502aaaaaaaaaaaad401540d030e080d82caa84aa942ab44aac42aa44aacf00c38b0360b0ab32ac8aaa32acccab32aca4030e9c0d82b3552a954aa54a0654d3fffff80000040ca99ffe01fffe00c0ca993e3f8fe3fa0019531faaf55ea6c0d1976cb22ca2c8b2a70310440d8a5f87878900cb152d
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom68 : ∀ r ∈ AtlasPacked.projected data68, LocalSafe 38498 40904 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data69 : Nat := 0x7fc3ffff87fffe6c034478d25b496d25b497180d81daaad56aa556ab57606c0ebd56ab55aad57ab80d81cf40154aaaaaaaaaaaaaaa81550340c3820360b2aa52aad0aab0aab12aad0aab3c030e2c0d82c3878783838382c0ca9b355aad56aa54a0654d3ffffff0000040ca99fff03ffff00c0ca992aa4aaaa4aaaa0aaab250347000caa8ea888aaab322aa8b903626c0d1a76cb2aca2cab2a70310440d8a5f8787c900cb152e
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom69 : ∀ r ∈ AtlasPacked.projected data69, LocalSafe 40904 43460 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data70 : Nat := 0x1fffffffffff007d03447f80fffe000fffe06d036078da5b696da5b6b7180d81dab23328c8caa322a8cc8b2332ac94030eec0d82d6b232ac8cab332aacccab232ac98030eb80d82cf5052aaaaaaaaaaaaaaaaa9550340c3820360b2800aaaaaaaaab0032a70e1e1e1e1e1f0b032a6cd56abd5eaf52819534d555555555555540a02880068c0819553e003001000881a3327555556aaa5034663aaa32aaaccaaaaa880c41b03469db2a282caca2a0c0cb11076297ab52aa02aa250748900cb252f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom70 : ∀ r ∈ AtlasPacked.projected data70, LocalSafe 43460 46176 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data71 : Nat := 0xfffffffffffff07d03447f83ffff003ffff06d036078b2caa28a28ab2cb2cab2cb2c8a2a4030f180d82dab332aac8aab322a8ccaaa32aac94030eec0d82d6c63318cc6311a8819539d326c992649938e0654e5555555555555600654e1e3e3e3e3e3e160654d9546555915544555191564681a34a065553ffffffff80040ca99f3b999ccce440d1993eaaaafd55281a331e221555555558a2440621c81b14efc07fc03032c57ab4aaa0aaaa50348900cb252f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom71 : ∀ r ∈ AtlasPacked.projected data71, LocalSafe 46176 49062 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data72 : Nat := 0x27398ce7339cce736403607f87ffffc07ffffc6d036078f007f007e007e01c0ca9da70c3870e3870e200654eb6319cc67319cd440ca9ced9364d9366c9c7032a72ffaaaaaaaaaab0032a70f3f3f3f3f1f0b032a6caa32aac8aaaa2aaacaaaa340d1a5032aa9c739c739ce80068ccf6959595057545715d5160622401b122068dc9555919119555554465d01b14a068d47889555555555689101887206c53bf81ff80c0cb15f2bab2a2b2a940d2050764901cb352f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom72 : ∀ r ∈ AtlasPacked.projected data72, LocalSafe 49062 52128 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data73 : Nat := 0xdce7739dce73b9cf900d81ff81f07c0f03c0f82c0ca9e3e01fc03fc03fc07032a769c78e1c78f1c78801953adcce7339cce73d1032a73b6cdbb66d9b671c0ca9cbffffaaaaaaaac00ca9c3cfcfefefefe2c0ca9b38e3cf1c79e1a068cd3ce73de739f000d199eb2a2b2aaa8a8a8aa2b200d8910346a4aaaa8c88aaaaaaaab2e80d8a50346a390aaaaaaaaaaa949c0cb3903629daaad02aaaaa0a00d203032c9782aad52aa8020712940d2252f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom73 : ∀ r ∈ AtlasPacked.projected data73, LocalSafe 52128 55386 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data74 : Nat := 0xdcef7bbdee77b9df900d81ffc1f07c1f87e0f82c0ca9e3f03fe03fe07fc07032a76bc78f3c78f3e78801953addee77b9cee73d1032a73f6edbb6eddb771c0ca9cbffffffeaaaaac00ca9c2ac02aa902aa902aa042ab1000d8d00346aca82aa0aa4aa0aa82a82a92c0c40d0346a9acaa6abaa8ab2ad2a8aac80c4430363000d1b9eaaaaaaaaad405401502c0c4480362a4ac2a0a90ac2b12b0aca00c43a0362a3a4925b6d381962eff9fff03032c5782aab52aaa020312940d2252f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom74 : ∀ r ∈ AtlasPacked.projected data74, LocalSafe 55386 58847 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data75 : Nat := 0x9991333322666665780ca9fea902aa812aaa00aaa00aaa00aaa8542040b032ab8fc1ffc1ff83ff81c0ca9da2ab8ab0aadaab0aa4aa92abcaad30563340d190032af5cacaa2a8a8aa2acacab2a8a8aa0c0d1d1032ab3aa2caaa2aa8b2aa8a2aacb2aacd03471c0caacb18e739ce718c4c0d19c2af12aadd2aa9caaa96aaad000d8b2082d400d1bb2b2aaaacab2a8aaaabaaa8092cc80c4400346e7aaaaaaaaaaae751f55ad0c482c0c4480362e4adab4ab6ac2ad2b0aa801cb280310e80d8b8e8a45229904a2612c9a4825b87a6221625583a4741ec938196aec9a8124a10929b2498203da190f2eac1c4a00764a00d255ed
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom75 : ∀ r ∈ AtlasPacked.projected data75, LocalSafe 58847 62524 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data76 : Nat := 0xe29ac2ca0a6b8b4b4baa29ac2c282f2b20f626c2c45e0b2affaa90aaa90aaafcaaabcaaabf2aab701965183d28b032af8aaad6aaaaaac4aaaaab5caaaaab121110908d987032af68aacaaa2ab4aa8aab2aa8aacaab4c4d890032ab5aacaa2aaacabaaaaaab2aaaaab4c7d9ce0d4b440cabceaaaaaa8aaaacaaaaaaab2aaab341d1c7032ab2ffefffffff800e8ccf595595655b55956954d8ea5500621d01b171c000013d6e15800004edb852a
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom76 : ∀ r ∈ AtlasPacked.projected data76, LocalSafe 62524 63246 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def dictionary : Nat := 0xa142850a142850e850a142850a1420142850a1428518050a142850a1440142850a142850c050a142850a1420030850a142850c00c2142850a1420023850a1428510008e142850a1430021850a1428510005e142850a1420002850a1428520000a142850a1470002850a1428518000a142850a1450002850a1428510000a142850a1430002850a14285080001870850a142000061b214285080001842850a1430000610a1428508000166c850a1420000590a14285140001642850a1440000530a142850c00014c2850a14200004f0a142850c00013c2850a1420000490a142850c0001242850a1420000475e142850c00011c2850a1440000470a14285080000f42850a14200003b0a142850c0000ec2850a14200002f5ea42850c0000bd7850a14300002f0a14285140000bc2850a14400002f0a142850c0000bc2850a1420000290a14285180000a42850a1430000290a14285080000142850a1480000050a142851c0000142850a1460000050a14285140000142850a144000000c385785100000030e10a144000000c384285080000030d30a143000000c2a42850c0000030a90a142000000c2142851c0000030850a146000000c214285140000030850a144000000c2142850c0000030850a142000000b36428514000002caf0a143000000b2a428510000002c850a148000000b21428518000002c850a144000000b2142850c000002c850a142000000a74c2850c0000029bd0a142000000a6bc2850c0000029af0a142000000a614285240000029850a147000000a614285140000029850a144000000a6142850c0000029850a1420000009f3c2850c0000027c70a1420000009f0c2850c0000027af0a1440000009ebc2850c0000027850a1450000009e14285100000027850a1430000009e14285080000024c90a1430000009324285080000024850a1450000009214285100000024850a1430000008f1c285100000023c70a1430000008ef42850c0000023a90a1440000008e14285100000023850a1430000007a142850c000001da90a14300000076142851c000001d850a146000000761428514000001d850a14400000076142850c000001a850a1460000005ebc2850c0000017af0a1420000005e14285200000017850a1450000005e14285100000017850a14300000056ac285080000014a95214600000052a54850c0000014a90a14b00000052a42850c0000014a90a14200000052142851c0000014850a1450000005214285100000012a50a1420000004a142851c0000012850a1440000000a14285380000002850a14d0000000a14285300000002850a14a0000000a14285240000002850a1480000000a142851c0000002850a146000000018708518000000061c214500000001861850c0000000615e1450000000185485140000000610a1490000000184285200000000610a1470000000184285180000000610a145000000018428510000000059b21440000000166985140000000599e1430000000166485100000000598e1430000000165d8510000000059761430000000165785140000000595e14300000001654850c0000000590a14a0000000164285200000000590a1470000000164285180000000590a145000000014e98514000000053a6144000000014e7850c0000000537a144000000014dd850c0000000535e143000000014d4851800000005352145000000014d4850c0000000530a147000000014c285180000000530a145000000013e7850c00000004f92143000000013e3850c00000004f86144000000013d4851400000004f52143000000013d2851400000004f4a142000000013c2852400000004f0a147000000013c2851800000004f0a14500000001264850c000000049761430000000125485180000000490a14800000001242851c0000000490a1460000000124285140000000478e146000000011e385100000000478e143000000011d485140000000470a146000000011c28514000000043870c600000000f5a850c00000003d0a14800000000f42851800000003b7614600000000edd851000000003b7614300000000ed7851000000003b5614300000000ed4851000000003b0a14900000000ec2852000000003b0a14700000000ec285180000000350a14600000000bd7851000000002f5e14300000000bd4851c00000002f5214300000000bc2852800000002f0a14800000000bc2851c00000002f0a14600000000ac2851c00000002b0a14600000000a54a9180000000295214500000000a5485100000000295214300000000a4285200000000290a14700000000a4285180000000050a14e0000000014285300000000050a14b0000000014285280000000050a14900000000030e12c000000000c364900000000030d318000000000c324600000000030c720000000000c2bc700000000030af18000000000c2a4800000000030a918000000000c2a45000000000308528000000000c2149000000000308520000000000c21470000000002cd91c000000000b34c70000000002ccf18000000000b31c70000000002cab18000000000b2a460000000002c8524000000000b21480000000002c851c000000000a74c600000000029c71c000000000a6f4600000000029bb18000000000a6ec500000000029af1c000000000a6bc500000000029a91c000000000a6a46000000000298534000000000a614c00000000029852c000000000a614a000000000298520000000000a614700000000027cf1c0000000009ebc500000000027a9180000000009ea450000000002785300000000009e1490000000002785200000000009e14700000000024c9240000000009324800000000024c91c0000000009324600000000024bb1c00000000092ec500000000024a92000000000092a4700000000024a9140000000009214c00000000024852c0000000009214a0000000002485240000000009214800000000024851c0000000008f1c800000000023c7180000000008ed4500000000023af140000000008ea4600000000023a51c0000000008e14b0000000002385280000000008e1490000000002385200000000008e14700000000021af1400000000086a470000000001ebd200000000007aac50000000001e852800000000076ec80000000001dbb1c00000000076ec60000000001dbb1400000000076d470000000001dab1800000000076a470000000001da914000000000769460000000001d85340000000007614b0000000001d8524000000000761480000000001d851c0000000005ebc900000000017af200000000005ebc700000000017af180000000005ebc500000000017a9180000000005ea450000000001785300000000005e14b0000000001785280000000005e14900000000017852000000000056ac600000000015ab1400000000056a4600000000015852c00000000052a4a00000000014a92400000000052a4800000000014a91c00000000052a4600000000014a9140000000005214d00000000014852c0000000005214a0000000001485240000000005214800000000012a5180000000004a14c0000000001285280000000000a14f0000000000285380000000000a14d0000000000285300000000000a14b00000000000613c0000000000184c00000000000612c0000000000184a0000000000061240000000000164c00000000000592c0000000000164a000000000005924000000000014ca000000000004f34000000000013cc000000000004f2c000000000013ca000000000004f240000000000124d00000000000492c0000000000124a000000000004730000000000011ca00000000000432c00000000000f4c000000000003b3400000000000ecc000000000003b2800000000000d4b000000000002f3800000000000bcc000000000002f2c00000000000bca000000000002b2c00000000000a4c00000000000292c00000000000a4a0000000000025340000000000094c0000000000005400000000000014f0000000000005380000000000014d0000000000000580000000000001400000000000004c0000000000001200000000000004400000000000010
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def witnessWord (code : Nat) : Nat :=
  code % (1 <<< 16) +
    (((dictionary >>> (58*((code >>> 16) % (1 <<< 9)))) % (1 <<< 58)) <<< 20)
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
private def fix071 : List Nat := decodeFix 25 29 2700334544 0x30d84f0c41186155280f824633c0a18954a8792445d7b9d1909e8a292a0ed07e00353ff7e4d6045ae1e215c7985ca5293ecdb0448c827af0910c4600835cad0843c341b5f330410158bbddb05b448e1902946c770703ed5c40aea5090804805259280f387a77082a315a6707523e7c961b00ebec800de436de2c0815561408dc5ddd40c005c7a3825d032181ca42d99930a5307178e81c312ad804cb0a8eed080ccf2b419858081ba6403a26880914ad31089c08b53b00481fd8f681860ec98028890d599a2064699c10085334ba070d7c0d01418be15f87836c2d30e1e3ac3c094433817a08a46b7e64828b7857410c21a732f241c9b26864208c34da225078210dc3086353c404cfc0e1f80000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix072 : List Nat := decodeFix 26 40 2910119651 0x310834942f19f3b7d4a88fce254600c9a6b450f06dd1e4021c3fc960b008ad5180bd4009945008248b580310c77fb833053886816906c56c40310a589811f837e72c00044dc40033808d4a160071144032f488b306430a3bc4411544dfabd01077a44428f90ec65aa306f321c3024addfa20093272b093904de09e6e87f19c034243731bb1706ceb9c18c0b534435e8d908482c8576c24100072f99429b4244a1cc887a141c0ebc5c5f3e1a0124614079419c6743f8eed0081a9d877c94889d0bd94d4d408a97b1711e9d1836584ed8a26a8275d3407f82134a708049c01c1b1c0717543286cad9003de1abfbd9c0af099404d0565209430dafbc06200a9dd21b81f4e59042d886109c040e56590644c3ffce77e8be125c0bc12f7a5bc302a5b4408ac80a381561bafe188dc8a65b8857045fab00fc83498721684e43d802dc5116269e851ed6402008e52fd5e0fe9c942fb08bff8c8a07d4864348c348402a384b8c4418b8746a3c99080f0b81704b3152ec307b60b81830000000 ++ decodeFix 22 2 3269674796 0xc024fcd40c03e03dcbd0b368202b7400000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix073 : List Nat := decodeFix 26 40 3325641107 0xb486138840bdc32ed13aa01e9d440b6487d8938904cf85c1cb5b914161718c2888b9e897a24a3f85569a4207c4b1ef60d0ebd0680a143db41d321158e1c76909d7f0a6c0d499982e4c7120b959029c28c0be831b4a7510a49c2c51b0fb0de10b012d37007e981ac4c1706ca97421a88149bf560f0e0b84ba4a23d4d9583ec05409e8210b0d0d02b8cc807101e4fc86380bdcf800c65105a7883b4bd95c6d451a0772706f4e541f8c179877730c8950c43342f1891ac098cd904bf18d94406503d4c741c24fbf8da06071d81c0710b510dc54029a5400944dbe241b39366b5c05fc22ad63060e1dcdc53ec5fdff3c90a05318469c74866b060671d7c04241894890e95654e412a0f9a6ad7d809a094038409fd47b28462a081fe00854a06c82fc02c001cc35d15b2175de205944625acda382f6b74097ca6becd1b064cb841d9812ca4a2b848a3b40fd0affdcd5390d786836bcd1ffe58902e1828070c20c496b2886591c02049228de7201162b4063046b27041838cab012cc000000 ++ decodeFix 1 1 3704703602 0x4d011160c0070

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix074 : List Nat := decodeFix 26 40 3712231064 0x21015c4c0099d0f77a858942d48480e98d1eb672826115c0dc01100e8010f6ea0028402c30af6606088b81eee15fc85579c501b8a5b504690d1b065cad02d3154475db204b54541220310a2b00040609013641fa3948a0f919901ea4874c0e96895a5900f0442b09d9685e7a4426c0d96c8f35045885c1c6cc25c14ac04b70a408059d585ab609360804124fc290a1b0148a2c0711e3f16b88945c0b81e1404da159f13e745c00ed496bbfb2120410481205ddb998f82d70cc13c432c9613f0a27a183e097297e23787c39bc0515de7217c91ac48b8afb12016a7bd023fb780e0865a561b20a663443a3013e5fa6c08cf50840ac38a73e4a8c89be03bb01bd5907b0ec3350649825032f1785ee80003bc1d3f52388d33e1437a10ad59d2902774b007ec22c0e3928e92c903614e17260570a73df4151cdeefb53009388f0076c2c50057f03892b400001f2b7cb205f834416c0ae3a6e8385a55601e9cb85b525e067e8bc0f3c1c60b00a8707d90233c67bb7cb286502381e48000000 ++ decodeFix 1 1 4179781889 0x44437f8b00268

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix075 : List Nat := decodeFix 26 38 4205471840 0x16028a97005219ff0aa038847e20243c5fe6505d054118c173c19ad7b2783b099415aca994823080a4bcc0270567b406802a4b200ea47838e22006874781fd04750bf292814020dc2889bf984a8aea8a043dc1471928211114441c7537b287892ea7464e06c421d82508b8cdcc2bb11ab4e46f0411dec08d8a2756661840f02007ac68b2306d112f37c257a210421172c36d954080887e1d7d8dccac807e4686f373680bec4401f400c924138f7fd4c34c850f1d55b00c9b1c00181a040c8e068b0ec138c16f07a0005c744c016c3a827f190f5401c5229c3606b12113ca3c1eb04a73e1bf840d3a8006093de8dbb03222701810e959055601e955409b7b13081000701ab01b2423b182c284c0c4c1493ad38b90b97d14ac1f3d5b20d48d82568e80a802711ac5506c81d029bc0264cc121a66bd05f015678ff5e0c009181cd02ae5b97b0cd68004cb41343c4c997b10b80b3c51edd8b298c80bc3042a3414cc2832e9c80ac8000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix076 : List Nat := decodeFix 26 40 4727200256 0x6a01a716407ecf5cc8b1b04229e8161c8e1e95ca0c375940011949ebfbb809aa940020419e5c3d8902b5c2e151fd20499038540405a85b1787c28c39bdc18d82dea5d338692b5c1694f7c3b60f13381f4530892bffb340d6f5946b53af9a31501b303dc60b42dac530e8de708c10c42e91dfbc88bbb5c0cd4038abd2281959ac037894413c5887c892813b94383688308d8c2414c51ac8dc9d89122a00a8595c8466d87735ac14656678bf81113126c5d0946e1f76b87f71180b1005897d2d19a6ca84e00940b066c0d32870459f993c123f02300380cb41d901f1a834f46810108f9f402d888f51c1106569569560cffd6c3534ef085615022c2100e946905ee001397d942d4039e64943854cce80c64b65d9d4f8bf441855a02955a2892347ab0a8f51184b70396770001911517406b21481bd80af14aba9669065a19805f8fe171d0e88e7bac233cd7a5647507e68902d340f23b28f81540ec09dc9b095ba904b9e1818b185c484b21fce584b0cc38574f380866ce420fc000000 ++ decodeFix 23 2 5321956769 0x601286f5083caf476c2418b4a8888a000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix077 : List Nat := decodeFix 27 40 5338713971 0x2903a7d1401bc50aebb044c4a958325488c2f562422560202d41716457118808c2896c033965da886aa30400d062919181c20203809aa1bae236caea03133f4b0328b8495069c2281b18c7bcf321842e9101040a4c5c8000d6bd0e29c4187d8527e09bf4104802386b917836ef6d0300112f55d0084864181564af8beb0016f455a285c1c63f8c0ec84aec59587940910ac363a818dc38e3f7f388fb94e193ff03e1c37c44c0032e3c3e4652a6e0e4548ac158e13256716821ae6104bdcb5bc38ca07ed8bc28c42418a26017312ae0c7c09c141d5b4f4e0488580604dd7380976c783148e1640b762947a18fa3c193a86ac8592496256c6f8188aa48d9d7e101b28ac3faac4b606b9629215fe3b2c01820700bed1402ac0bd48c4e635361909f0a6c892782066c00f945c9710db7f04fd8abed0f0012e561c1d5c0adae761c7a49760e3e620e65002557b65033d03d9ce09514b0c1801f836406e00013419c03283e2ca5e1586a404302606132840a244f0000fa4af55af39038c9e00dc8000000 ++ decodeFix 25 5 5975334038 0x5982d352a0c9a1e3f30bc8e568903035461f1f75053b6a823a08213d1ee8b08000aae83fa2bab84ed702218e000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix078 : List Nat := decodeFix 27 40 6139916324 0x8d84560c009b04bdfda255bef0104c8610133c72061b41a18755394cb4e308107101bf9a98a078398f8d681b9080decbd6877a972001004841664609564303640789a1a075f2d9310291d17db20c9a250a0845c0d3fc9ab9b69b0e9ccc1e894b67011aa0505e830119fa071c5e4b042f051a19ac606c984c20591378c2800ff961257ca2a3e9700169d43181b7258432d254ea02617702830359c918ec800a9707b67502b5595b0c4cf82eb9baed21764b203b0100c5f1751a1fc88678037c68c0418a6ad407c80b4eada5c9491f2441c14e7576b23064a007ad2d28d7d1167dac3317c1642d3d1090d701c06b857a0864f844ad021e9649d9b3a24f1cd6614b306dd53245561a089c8c00bc3fd08995daf047b84b5320db0fb357627a077af0608e2b60a60fb0017646c940a2a0380950a4e734150b8d420079c9822a9c48d1270a02d80c3f662ca0346fc013669d5ea6ba23625705311211bb6b2b7d40044bd646c9eecf82f066415680a09669ae07ace800fc04a75d60702820a80580000000 ++ decodeFix 1 1 6790112075 0x25028e4481326

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix079 : List Nat := decodeFix 26 40 6816362486 0x409a35ec3764a398f9571b42e146a202f74cbbd892b0bc120c105651c323f5614c89d34e8b703c1cb62dce71f363dab2a147628a8901a7d6b748fa2880559677c6cea602968800dbd6c9569a702ee24808306ae528c2865e03429e5f21e9f888cd7a783940204a2088906800804bdb071eb03a160e14fd6d4d8151bd2e87c4cd7fced4fa110044e3800258367da3564797821a98a5fa55c9509c008005fec7987c12203ebc808f6928a080434d7da12943dd8d6a8897dc37828e1c4ede89287b2d00129c70d9b21796f6d9c104825be7617b47c444b0e825295a88a6168c0458010b2c7b28d40bac5b2c8aedeac98cae0c03d0e369ad5c38fbd0ac72ea39b7c78e0f7c8e04ab06604f5988de43381fd4040248b2968aab445a9ca781c8f0dd4234541c541ce003a9a28bce61c0f9b3d5b82f8bb404edbc42605c0c472841e904e1932b292f3000466648248503896ae1848d552ea6d9f08b086403f86ffe764e92632b82e4f1f6dbb6f0b2011431c8c8aa1ac9142c56825d4000000 ++ decodeFix 24 4 7631379038 0x39679db012f0122b821c19e6df0659f2eeb4039e11a145558a41ec71a3655121648000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix080 : List Nat := decodeFix 27 40 7670754815 0xca095dd9416b839f4abd2c625ca81ed046e8a3f1c30ac9a007c45ccedd2c071e5680d5a8d9fbbac905430c25a9db8085d654a1ab8186618032b95c79b6031cdb7fa19731631a2a9149786312bd850811a7c0f70252aaeb102614f4108e7de0a05561f16a20bc10bc9d7298165f4b0249036c906ac9cad3c454690fe94fbdc7f99400632ded3d94024e102f18f703c67996f07454f82fc08a7ea58989225a40e79b8046f03c7e713216c671d3d16f80d10010098332b2e54f078d7980991509e5b449b975f074f80b219732cb5593e0d2c41d8995582031060b9a29049df2e086c58031c94786319c85ad0c41d94403f398ca752622b3060b2dd3000eda60155f9078f74b28051a2601da9823f79892888e1509ad8ab63917cddb2ca5fd81f148106088060008c909d12d4872c9175829d8897cbdb2917f96c2f34b80ff0800a3a6b24ef8addc8f4a6710efe15a5051ada77209cc2604ab59bffb93812651e890d56c7b1d4c86fc2d012c402c31a986120a5405fa034c326021ce98908748000000 ++ decodeFix 24 2 8620966415 0x833edd58814e267894c0421525b005c000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix081 : List Nat := decodeFix 27 40 8664308585 0x8a4b5781d65403e9e0cabc9166ca344c0fccaef2c871e0e06d20b57940093f1fac9986eb4a7dc43903781c6e410a9a61df442d2c000fc04d2f4636405aa409a00b114ee8c0734a4029f1a3b4a31528f5624bc54bf783724cf3ca665e9aaae02f30c4cba3f1f3d1df7d149f32a7ac97bc065467b8f814481c068c947b72804096928004e6511734ce1fdc1b00115205342ef23af5b0e17bd33e2a120d23ab856e055419321c568a2424ba4437ef47e71520e0c23523af342d6e3183250d88d3369038fb7aa411bc1f00aed241aa41205466a5f3787c327c07020b019410d85c9c389319c95191a98605229dc24e82c6c8202518555a13d447324e9662705220b4fbe8c180b40baf56844109398d3440960824282cc110f461027394610c20fd45810e1dc31409eb2eac5208a0dab9c019f09a3fcb64849b9581f54b1d000c78357ad4179c279f5eacc34671815a644041db202ed78e04ab942622a5a1b47d78a6fdda0c8e8c024590e03c64463d7a3c249c3e02b420ba9704652942483b08000000 ++ decodeFix 26 4 9639135581 0x1c99cb18879a401a8837693b83b842763662fe17915b8dc1521d30b410180c8d9403b8000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix082 : List Nat := []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix083 : List Nat := decodeFix 25 40 9776538098 0x120dd0bc44505e9b346b203973a805a83f53ace00cd92904e610171c9e00ae1e2024f5cd9a77f982997096e44f38de5e0e2f65068108ef3743a27395201230fb11247838d97e035816e69962848396c01142098142a0adf7681190c14c2a38161151004a2f11143600a29f404ae1def89c911209c8624542bd32b303305f00cea26a9c6b22a8c1404190c3e4357474bab4098820bcef1e84a40ac20556af03a0708cb12039a03daff6dc237b1d0ecf16995a8046b700e30ac01be37a50989230404849a232fe04bc3c004b1dfe3d5b848f070092702bddc41c24e21a044a1b56e83e01ed2ec08941a61012f18251782ac04dd4824e07b10900a507d8c85d013a120013005ee7ba380fe1d8038c2b09c8502306a481bc88bf32d401a7e5b07f22d026a2ec5b41820cba0eab1f669a9dc042d44a5f8e2971410838777c4e446c12387cee0e74502cbc0041752da04fd3a9dbd7f85d15580fc00134e80112ad8900a911aa9e0b60e7f630332b39d3f44c66e2381df4000000 ++ decodeFix 1 1 9989084114 0x374439caa2070

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def primes : List (Nat × Nat) := [(3,0),(7,0),(11,0),(13,0),(17,14),(19,1),(23,16),(29,20),(31,23),(37,31),(41,37),(43,6),(47,28),(53,50),(59,49),(61,48),(67,39),(71,44),(73,22),(79,1),(83,72),(89,58),(97,24),(101,86),(103,58),(107,46),(109,20),(113,40),(127,79)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row071 := decodeRows primes 0x40040000001102000000112f46831cda880ad9c60b1684ff415126024860120000810c485e321002e02011241f4438890904a012523100c901e58b55aa480720c288e9358940149d64988f6787600548682204ee166d81ce800c4dcaba8c626934b4d8985804f3aa88378ca00a6e9c5cc37a19200090314080088098f5e329359c281ba27c1b888ec196bf5a73970601b5128a4c0cc0ebb4a5bae000000000001620e8fb949c158839a6cd5978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals071 : List Nat := [2700334544,2701433975,2703731117,2721375044,2728419752,2736122153,2739236519,2741963012,2751454877,2755629194,2775243980,2787843497,2805312662,2806242227,2807062970,2810138714,2814557756,2822748008,2824754474,2844171626,2853898721,2856722780,2868527723,2872803299,2880767405,2889151862,2891749376,2896641347,2903020139]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w071 : Window := ⟨2684354560,2907536523,13,row071.1,row071.2,vals071,32097,34103,AtlasPacked.projected data65⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked071 : (fix071).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band071 : Interval 2684354560 2907536523 := by
  apply certified w071 early high geom65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked071
  have eq : (fix071).map LowResiduals.number = vals071 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row072 := decodeRows primes 0x415126834860138000850c485e3a5102e020d1251f45b9a90984e012521180c901e58b15aad92720cfc8e9758940149d64b89f66876205496b2004c41a6c81ce800c4dcaba8c6a6934b4d8985804f3aa8837a880022a8058c1001920009031408108849af5e329359c281ba27c1b888ec196bf5a779f0601b5128a4c0cc0ebb4a5bae000000000001620e8fb949c15a839b6cd5978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals072 : List Nat := [2910119651,2921856017,2929485389,2932927055,2942101979,2951429336,2956743422,2960190320,2971092728,2979523193,2999411924,3003605435,3012391511,3023523704,3029180801,3064488254,3064952978,3067129145,3072296411,3072864086,3098520554,3100209758,3106263452,3108641720,3133201913,3145077308,3148694519,3153798293,3165193271,3182938769,3188049230,3197007956,3197586677,3201250337,3208350437,3221424797,3221464034,3225644354,3235764359,3268513883,3269674796,3273739016]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w072 : Window := ⟨2907536523,3282256890,13,row072.1,row072.2,vals072,34103,36234,AtlasPacked.projected data66⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked072 : (fix072).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band072 : Interval 2907536523 3282256890 := by
  apply certified w072 early high geom66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked072
  have eq : (fix072).map LowResiduals.number = vals072 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row073 := decodeRows primes 0x801a0a140aca304b011835b0052512546831cda888a99860017a4ccc9512fc349601ba260858c4a5eba5002e038d1271fc5b9a90924e01276318cc901e59f55aad9a600404800000000000000200866876205496b2a04ec1a6ca1cca02c49cbfa8c6829300808105a00838884250880022e8858c1201928009039408308849af5e329359c281ba27c1b888ec196bf5a768702010412a8040cc0ebb4a5baf2a1160b081dd620e8fb949800000000015978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals073 : List Nat := [3325641107,3330274307,3339853025,3342000503,3355763036,3367296809,3368528243,3379456064,3385901837,3398705186,3399251138,3399905801,3416266934,3417877823,3425514410,3431797661,3434070272,3448480577,3460346909,3476860151,3502915895,3506002376,3507548735,3512898230,3551762525,3553749029,3555914546,3566547071,3575020094,3600295562,3616748651,3620006162,3627420107,3637741781,3641785586,3646708712,3656646194,3685552712,3694455515,3697793006,3704703602]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w073 : Window := ⟨3282256890,3705240010,14,row073.1,row073.2,vals073,36234,38498,AtlasPacked.projected data67⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked073 : (fix073).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band073 : Interval 3282256890 3705240010 := by
  apply certified w073 early high geom67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked073
  have eq : (fix073).map LowResiduals.number = vals073 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row074 := decodeRows primes 0x841a0b142aca30cb011835b8053592546831c92888a99c6001784ce49512f8349601b8a60850cce5ea0000000000000000000000000301256310dc001e58f550a51a3204fc8a935c940100d64b89b66877205496b2a04ee1e6da1cc200049426084002810b808105a00838884258c80026e8c58c1281928089239408b08849bf5e329359c281ba27c1b888ec196bf5a768702010412ea0c0cc0ebb4a5baf2b9160b081dd620e8fb949810883920455978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals074 : List Nat := [3712231064,3719029268,3720889028,3732971030,3744389252,3746432000,3749336069,3763946426,3778721306,3780998909,3798486170,3800402924,3802828571,3804652715,3808365545,3809669603,3816331076,3835211243,3866566658,3890853860,3894182213,3900333278,3921922205,3922240178,3953955869,3970481447,3997570433,4010307989,4024557092,4028927681,4037794511,4039868003,4043081870,4065382379,4082448632,4117443965,4120340012,4121454356,4147480010,4165270898,4179781889]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w074 : Window := ⟨3705240010,4182843040,14,row074.1,row074.2,vals074,38498,40904,AtlasPacked.projected data68⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked074 : (fix074).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band074 : Interval 3705240010 4182843040 := by
  apply certified w074 early high geom68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked074
  have eq : (fix074).map LowResiduals.number = vals074 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row075 := decodeRows primes 0x851a0b142aca38cb819835b9053792e00821410800241c002160472c95108414020088a4080840e58a05002e010410709c1bb880922701276310dc801e58f550a71a3304fc8e935c940141d64b89b2286320400602a0002080ca1ce2000494260840a2814b808105a00838a84358ca0026e9c58c128196808b239418b18acbbf5e329359c281ba27c1b888ec196bf5a769706019412ea4c0cc0ebb4a5baf2b9162b083dd620e8fb949810883920c55978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals075 : List Nat := [4205471840,4249725356,4255094660,4256357192,4259168513,4281612800,4281769676,4284330104,4307079500,4368763397,4371102599,4433046536,4448339213,4458029978,4462909307,4492490726,4496325221,4497828575,4499533547,4504838336,4504889828,4511734043,4520679224,4556397401,4563258761,4573905647,4592433107,4596766037,4617193436,4618533230,4627560710,4632234437,4640113319,4645780967,4656894569,4658577380,4664862260,4692121310]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w075 : Window := ⟨4182843040,4721929000,14,row075.1,row075.2,vals075,40904,43460,AtlasPacked.projected data69⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked075 : (fix075).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band075 : Interval 4182843040 4721929000 := by
  apply certified w075 early high geom69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked075
  have eq : (fix075).map LowResiduals.number = vals075 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row076 := decodeRows primes 0x23b868480e82892902218014e8d1abe2050001100e020bdb811820a1052592e02821410800259c402162472cd510dc148e019aa60858c0e5efb5112e038d1871dc5bb8909a6f01276318dc801e58f558af9a2200cc02834000004080428936686320400602a00420c0ca1ce200049c2608c2a2914bc08905a04d38a8437e000000000500012000800321900880868a1f5e329359c281ba27c1b888ec196bf5a769f0611b512ea4c0cc0ebb4a5bae0b9342b083cd620e8fb949c158839a2c55978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals076 : List Nat := [4727200256,4730892623,4756436435,4766596910,4767589088,4781721668,4798373729,4820048375,4842163709,4860089012,4862797910,4874749427,4878543932,4885426730,4901091968,4940320745,4949733161,4951670600,5012044634,5021746784,5022109661,5043532244,5067025043,5093618393,5112150965,5133352733,5143068761,5143300886,5146352885,5149346120,5211186041,5220803444,5237040938,5240050055,5246019854,5264882450,5269182830,5295700013,5305013954,5321122637,5321956769,5327700311]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w076 : Window := ⟨4721929000,5330557440,14,row076.1,row076.2,vals076,43460,46176,AtlasPacked.projected data70⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked076 : (fix076).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band076 : Interval 4721929000 5330557440 := by
  apply certified w076 early high geom70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked076
  have eq : (fix076).map LowResiduals.number = vals076 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row077 := decodeRows primes 0x23b868480e8ba92982398014e8d1abea851003100e022bdb811828a1452592f06831cda888a59c60a16a4f6cd512fc148e059aa60858c4e5efa0110203080060d04108000a0d01002310d4800049240a28881200cc028348040048804289b6686320441602a00660e0ca1ce202c4dc2fa8c2a6914b8c8905a04d3aa8437cc2002408c52c152303800321902890868a3f5e329359c281ba27c1b888ec196bf5a769f06119012aa4c0cc0ebb4a5baf031302b08109620e8fb949c158839a6cd5978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals077 : List Nat := [5338713971,5378013770,5379606251,5387755574,5391311012,5393329940,5419034792,5420457590,5431724933,5432235443,5438799221,5474976461,5509972232,5531296517,5560527143,5563833908,5578605119,5581760810,5584318001,5589049205,5668068269,5678106341,5696541056,5704681967,5719622114,5783193194,5790635597,5813644835,5831664512,5850290504,5856710492,5878307564,5891397599,5893053857,5900310062,5913229649,5916610478,5928714713,5964565934,5975141156,5975334038,5992632557,5994763745,6005450096,6007432352]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w077 : Window := ⟨5330557440,6017699610,14,row077.1,row077.2,vals077,46176,49062,AtlasPacked.projected data71⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked077 : (fix077).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band077 : Interval 5330557440 6017699610 := by
  apply certified w077 early high geom71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked077
  have eq : (fix077).map LowResiduals.number = vals077 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row078 := decodeRows primes 0x219640600a0281418038804488900bee851203100e022bdb81183da5453410602030040880090040111a46a0100254201c0432860800c44103a0110203880860d44188000a0f01002318d4800059241a28881200cc068358040048c24289b6686320441612a006e1e2ca1ce202c4dc3fa8c3a6934244880520053080c176ca00a668c5ec17a387808b2390b8b1868b3f5e329359c281ba27c1b888ec196bf5a779f06119412aa4c0cc0ebb4a5baf039302b0810d620e8fb949c158839b6cd5978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals078 : List Nat := [6139916324,6142356239,6144987305,6221374598,6240321596,6295809935,6299020583,6318961274,6329768366,6330534884,6361909244,6371782205,6372553274,6376152275,6395511713,6406997165,6430339562,6454016168,6459495941,6460978016,6464633324,6473047268,6485296079,6501470831,6543611336,6563280734,6574354874,6610461503,6615811289,6641013206,6649018115,6650754710,6681261128,6685213013,6686396846,6703288133,6731176268,6774996902,6779210903,6789155915,6790112075]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w078 : Window := ⟨6017699610,6793320960,14,row078.1,row078.2,vals078,49062,52128,AtlasPacked.projected data72⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked078 : (fix078).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band078 : Interval 6017699610 6793320960 := by
  apply certified w078 early high geom72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked078
  have eq : (fix078).map LowResiduals.number = vals078 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row079 := decodeRows primes 0x219e68600a06c9418038804488900bee00080204240221580098210d051612606030048880098040115a46a05012f4201c0432860840c44103a4112203880860dc4188100a4f01022318d4800a59351a28881204ec06835c140048c24289f6687720445612a006e1e6d80c4000c4d838a0c626814345880520053880c17eca00a6a9c56c37a303808b2394b8b1868bbf5e329359c281ba27c1b888ec196bf5a779f0611b502e2480cc0ebb4a5baf039302b083dd620e8fb949c15a811b24d5978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals079 : List Nat := [6816362486,6829513232,6881904587,6889244225,6911455406,6949737779,6954856037,6983971013,6984993794,6990506210,7020552446,7020815174,7027501115,7064838146,7101971159,7111076033,7112170376,7114605794,7117079384,7124475146,7154158322,7219009628,7262167652,7308802784,7348625468,7352196575,7367748992,7389605585,7417946300,7420062428,7452707195,7459712675,7483606028,7525010138,7526746181,7559474207,7579718870,7580789543,7583899634,7594621163,7631379038,7634067983,7649988803,7650286499]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w079 : Window := ⟨6793320960,7669022490,15,row079.1,row079.2,vals079,52128,55386,AtlasPacked.projected data73⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked079 : (fix079).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band079 : Interval 6793320960 7669022490 := by
  apply certified w079 early high geom73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked079
  have eq : (fix079).map LowResiduals.number = vals079 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row080 := decodeRows primes 0x639e68680a06c9418039805488910bee00080a04240221580098219d45361270603044a8800d8040117a46a05512f4201c04b2860840c46503a4112a038d0861dc4198100a4f01262318dc800a59751a2c88120cfc06835c140148d24a89f650132004c292a04e21e4980c6000c4d8bda8c6268143cd8885a04d3aa8c37eca00a46145cc372385808b0204b8b1828bbf5e329359c281ba27c1b888ec196bf5a64970610050040480cc0ebb4a5baf0b9322b0835d620e8fb949c15a811b2cd5978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals080 : List Nat := [7670754815,7672483730,7673207804,7720981046,7815090671,7817767106,7863343871,7887469280,7896479645,7901626631,7909774091,7961509757,7986822902,7990786715,7993717223,8002138202,8023602827,8045108090,8062369247,8063828237,8085888872,8112715994,8142555167,8200229117,8209305506,8211284846,8269697747,8305337714,8308928120,8315108657,8348106674,8352978191,8359471052,8426386565,8432681267,8495006270,8537842169,8574437735,8593026038,8600622413,8620966415,8631051362]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w080 : Window := ⟨7669022490,8657423523,15,row080.1,row080.2,vals080,55386,58847,AtlasPacked.projected data74⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked080 : (fix080).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band080 : Interval 7669022490 8657423523 := by
  apply certified w080 early high geom74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked080
  have eq : (fix080).map LowResiduals.number = vals080 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row081 := decodeRows primes 0x23a609280601280980108050a800024204080a1426022158009835bdc53612706030c4a8800d9060117a47bcd512fc241e05b2a60858cc65a7b5112e038d0a71dc499a109a6f01266318dc801a59755aaf8a7004188494001401409343097658572054d6b2a04e61e6d8000000000000000000004bcd8985a04f3a88c37eca00a669c5ec37a387808b2284b8b58ecbbf5e329359c281ba27c1b888ec196bf5a779f0610b512ea480cc0ebb4a5baf2b1362b0839d620e8fb949800000000015978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals081 : List Nat := [8664308585,8681467937,8699395967,8761530524,8782658246,8818318259,8828705069,8852011310,8862120185,8886590345,8890739945,8916045521,8925718436,9025620068,9044283806,9050106530,9072229451,9073056977,9100941743,9105005324,9114259061,9157371407,9175254476,9186429170,9250604828,9293607101,9320101514,9339563375,9346200554,9361912436,9406706480,9431802782,9459308609,9465111224,9466375817,9501320012,9613822760,9619769288,9623911043,9632118428,9639135581,9669743774,9706862492,9706971167]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w081 : Window := ⟨8657423523,9765625000,15,row081.1,row081.2,vals081,58847,62524,AtlasPacked.projected data75⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked081 : (fix081).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band081 : Interval 8657423523 9765625000 := by
  apply certified w081 early high geom75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked081
  have eq : (fix081).map LowResiduals.number = vals081 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row082 := decodeRows primes 0x23a609280601280980108050a800024204080a1426022158009835bdc53612706030c4a8800d9060117a47bcd512fc241e05b2a60858cc65a7b5112e038d0a71dc499a109a6f01266318dc801a59755aaf8a7004188494001401409343097658572054d6b2a04e61e6d8000000000000000000004bcd8985a04f3a88c37eca00a669c5ec37a387808b2284b8b58ecbbf5e329359c281ba27c1b888ec196bf5a779f0610b512ea480cc0ebb4a5baf2b1362b0839d620e8fb949800000000015978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals082 : List Nat := []
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w082 : Window := ⟨9765625000,9773126440,8,row082.1,row082.2,vals082,58847,62524,AtlasPacked.projected data75⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked082 : (fix082).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band082 : Interval 9765625000 9773126440 := by
  apply certified w082 early high geom75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked082
  have eq : (fix082).map LowResiduals.number = vals082 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row083 := decodeRows primes 0x63b649680e8de82980308050e8912be6850a0b142eca33dbc198399dc53792f46831cda888ad9c60b17a4fbcd512fc341e05baa60858c4e58fb5112e038d1a71fc59ba909a6f01276318dc901e59755aaf9a600000000000000000000000000000000000000000000000000000000000000000004bcd8985a04f3aa8c33e000000000000000000808b2394b8b58ecbbf5e329359c281ba27c1b888ec196bf5a60000000000000000cc0ebb4a5bae000000000001620e8fb94d800000008015978847a7243a8f6dd0d617650facf50d99d25c3762de9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals083 : List Nat := [9776538098,9800080496,9804711656,9804751196,9825369881,9835878545,9853938092,9859376669,9860337980,9866237456,9868530395,9869940671,9870329402,9871357898,9872633066,9873497450,9875289170,9875648522,9883511039,9885923864,9886038095,9889000196,9890010881,9901903646,9904049165,9905653907,9914675972,9925251485,9927213350,9933382478,9936549464,9937617506,9939118331,9941175071,9943517180,9946113131,9968975378,9971084363,9972121910,9988168409,9989084114]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def w083 : Window := ⟨9773126440,10000000001,13,row083.1,row083.2,vals083,62524,63246,AtlasPacked.projected data76⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checked083 : (fix083).all LowResiduals.checkRow = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem band083 : Interval 9773126440 10000000001 := by
  apply certified w083 early high geom76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro n h
  apply LowResiduals.row_two checked083
  have eq : (fix083).map LowResiduals.number = vals083 := by decide +kernel
  rw [eq]
  exact h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem full : Interval 2684354560 10000000001 :=
  (join (join (join band071 (join band072 band073)) (join band074 (join band075 band076))) (join (join band077 (join band078 band079)) (join (join band080 band081) (join band082 band083))))

end HeptagonalAnnulus.CompactRange.Piece4

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1_H2_R1.H4 := by
  intro n hl hu
  exact HeptagonalAnnulus.two_le_ncard (HeptagonalAnnulus.CompactRange.Piece4.full n (by omega) (by omega))
