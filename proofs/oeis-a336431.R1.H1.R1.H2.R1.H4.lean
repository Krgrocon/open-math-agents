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
private def banksrowPaired23_00 : List PhaseBank := [⟨2,0,2,2,5,11,524256⟩,⟨2,0,0,3,3,18,3145740⟩,⟨2,0,5,2,23,10,524304⟩,⟨2,0,7,2,57,14,4194306⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired23_00 : PairedRange 23 8192 9216 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired23_00) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired23_01 : List PhaseBank := [⟨2,0,0,3,3,18,7576014⟩,⟨2,0,3,2,8,17,288288⟩,⟨2,0,7,2,47,14,524304⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired23_01 : PairedRange 23 9216 10240 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired23_01) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired23_02 : List PhaseBank := [⟨2,0,5,1,3,4,3195660⟩,⟨2,0,1,3,7,9,4849746⟩,⟨2,0,3,2,5,17,9216⟩,⟨2,0,5,3,57,2,333984⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired23_02 : PairedRange 23 10240 11264 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired23_02) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired23_03 : List PhaseBank := [⟨2,0,5,1,3,4,3729180⟩,⟨2,0,5,2,11,10,4325442⟩,⟨2,0,5,3,49,2,333984⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired23_03 : PairedRange 23 11264 12288 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired23_03) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired23_04 : List PhaseBank := [⟨2,0,5,1,3,4,7989150⟩,⟨2,0,3,2,3,17,131136⟩,⟨2,0,8,2,69,7,268320⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired23_04 : PairedRange 23 12288 14336 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired23_04) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private def banksrowPaired23_05 : List PhaseBank := [⟨2,0,3,2,3,17,6710886⟩,⟨2,0,3,3,11,8,589968⟩,⟨2,0,8,2,67,7,1087752⟩]
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
private theorem rowPaired23_05 : PairedRange 23 14336 16384 :=
  PairedRange.of_band (by decide) (sevenCheck_sound (ss:=banksrowPaired23_05) (by decide) (by decide +kernel))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem rangesPaired23 : PairedRange 23 8192 16384 :=
  (PairedRange.join (PairedRange.join rowPaired23_00 (PairedRange.join rowPaired23_01 rowPaired23_02)) (PairedRange.join rowPaired23_03 (PairedRange.join rowPaired23_04 rowPaired23_05)))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem earlyPaired23 {n : ℕ} {w : ℤ} (sq : (23:ℤ) ∣ w^2-(40*(n:ℤ)+9))
    (nz : ¬(23:ℤ) ∣ w) (hn : 167772160 ≤ n) : TwoPractical n :=
  paired_octave (B:=8192) (by decide) rangesPaired23 ⟨7,(-3),by decide⟩ sq nz (by omega)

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

namespace HeptagonalAnnulus.CompactRange.Piece4
open LowJoin PrimeFormal HeptagonalWheel.Packed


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
private theorem good13 : PolicySound (167772160,23,0x141eb3) :=
  policy_of_table (paired:=true) (roots:=[3,7,0,0,10,5,0,6,0,1,8,9,11,0,0,0,0,0,4,0,2,0,0]) (by decide) (by decide +kernel)
    (fun _ _ sq nz h => Low.earlyPaired23 sq (nz rfl) h)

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
private def ruleset : List Policy := [(163840,3,0x3),(10485760,7,0x53),(163840,11,0x97),(2621440,13,0x1ab),(2621440,17,0x7417),(2621440,19,0x6a193),(167772160,23,0x141eb3),(167772160,29,0xe8630bb),(41943040,31,0x90ea3db)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem early : ∀ r ∈ ruleset, PolicySound r := (policy_cons good06 (policy_cons good08 (policy_cons good09 (policy_cons good10 (policy_cons good11 (policy_cons good12 (policy_cons good13 (policy_cons good14 (policy_cons good16 policy_nil)))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem high : safeRows [] := by intro r h; simp at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data65 : Nat := 0x3aaaaafd55555eaabd03287fcaa2a8abaacab2a8aa0ab2acaa2aed0361b00d1160328f8caabaaaa2aab2aaa2aa92aacaaaa4090e840d10e0328f6a3b308ccb223a88cc2332cc8922ec0d8200928bc0d13d61ff00ffc07fe0301a239d4444444455599999111544444101b06a0689655966591675157591475117551606c1e01874c0689e1559565515455d565595755161255381b08e0689d9651641a459459661a4596181876c06c15396597545d65a5965e5d6006232a061db81b073ea9555555555555570cb0387060656381b07254ac954e8d560a155b4a128d682b0800655c720984a2916cc04020144a2412182c4050746102d897032b21b9ce73de300ca97a8b28baaacbaeb29d0f666c0d193032addb25225326024a24971166901cb040310280d8c53ffffcf5b04b1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom65 : ∀ r ∈ AtlasPacked.projected data65, LocalSafe 32097 34103 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data66 : Nat := 0x4925906104165904924924a28a28a28a3492492496590417e1693201b06c121fe81a27a0652ff2492554aa6db449249249092510881249249248400e016c950387da06c058595d8068af12c968944a26030120904864b25922130944a05026405b2480e1e301b042068a6d466551994466511954465111946f85b25e06896b3955555af25555578f955555628841530061c301a279c925105105144924924a2cb28b2892492418511a061c101b08e1255a81a29957559645d5755954559455955e01871606c1301a2785991274451d996665991146806a348061d381b07659759465d6516594651654a0e56181876c06c1d324a2512c930964a2492512896494481072b0035195030edc0d849e4924b49b09001224924924a11202c2c4480b62ec4d283032b2492546112494124492580912494940588361e9590bb3800656474594555555575951048836068c981956effffffe0db85fad2bab2b2a901cb040310280d8b52f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom66 : ∀ r ∈ AtlasPacked.projected data66, LocalSafe 34103 36234 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data67 : Nat := 0x124924184105964924924924928a28a28924924924924107201b06c121fe81a27a06527f24924a4924db24924924929248080924924924948054061f681b0161057601a29c4b25a2512898498482412592c964b04a251289349b412903841548061e301b042068aed24a28926145124b289241a6124b30b24984124b37025210092a500c3bb0360bc0d15d64aaaaaaf02aaaaab10aaaaaaf18030eb80d8060344f3aaaee88aaaaaab3332aaaaae88d030e080d8350344f2aea92a2acaeab2a0acabab2abc030e2c0d8260744f0945144928b30965944928a28945164930990f2f40311a4030e9c0d84b25928984924944c24128964924944a24684a3860a1d281956c06c2532492492492492836d211b0136024d491164404d2c30762040cac9eaaad01404aaaaaa9d02c2c43b0f4a0c0cab92af52aae52aae12aadb21366e8258c0032ae3904165984a28a28a289641440e21387963a16ccd81a38eca25968a25928c0512903cc280b489c0c411036317fffffd0e2052f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom67 : ∀ r ∈ AtlasPacked.projected data67, LocalSafe 36234 38498 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data68 : Nat := 0x22ac8f0355555555555555554aaaf83c3216caf0595fa0689ff24924989249124924924924c8c064924924924932b3612905849554061f681b0d8068af175559659514515575d55659554548061e301b0420689ed567555955675559556455599555d81b028061d781a27ac55581556155585552555495565c06c0303a259ebc2a815555555555556acfaa2685a31a061c101b0794931a24931204925208924a68124909a2492860797261e8de01871606c2615665591557655999566559a01a8d201874e06c1d934a34828146185a20a2ca0516414ca2604d2cb0b10342519b0b62940cada6aaaaaaaaaad45455856100f4b305d981032ae7924924a4924c124924924924b701107462c2044809620c0cac92abdaaaa52aaa72aaba80910e8158c0032ae392690518492ca28b249451661a95101883a16cd3841636068ebb28945928964a3094483072ca0312270310440d8c5ebfcaa44abca04d30a0962900cb352f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom68 : ∀ r ∈ AtlasPacked.projected data68, LocalSafe 38498 40904 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data69 : Nat := 0x4025024d224924924924924924924924924924b09069049190b65900d85e082bf40d14feaaaad52aaaaaaaab80aaaaaaaab87c4cbed0361b00d13e2518884592c965c2c164c2614ca45128945a2d1049d132e8425124030f180d84dbb23b28ceca233b4ecc8b23328ccd0d46500c3bb0360f5928b28825105184c28a2096516512ca2ca24945f88b2061e8cc01875c06c267498ad24892492492492492492492493234924d58797661aca686231a061c101b0b94931224925264924a04924a68924949924928d84b2261a8de01871606c26158055a055a895fa950e958241620a09a5160655d928828824145964a2082890614414ca26c2d8cb0b10603d2a5032b29924924924924924924a8d449a0136a609b3800e8d904080206564f555570a15555555568900ac4881a3060655c955e555525555055559404884a068e0019571c92082c92492514612492c9d0b669c24b3903626c0d1c76cb2acbacab2a80d489c0c4110362d7929244931b8492608496c082c4a80f4c900cb452f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom69 : ∀ r ∈ AtlasPacked.projected data69, LocalSafe 40904 43460 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data70 : Nat := 0x6826844492492492492492492492492492492492626a06d5e092b900d836030ff40d14ff1049a24924924924a4136824d024924924924c69a42c1cab60f46a80c3ed036138944a21104b2592ca65128944a29144a25128c24121c1cac70f46900c3c6036136928b28a2594594492ca2c926145164a20a289251be1aca6862328061dd81b09ad6765591956665559995676559a62accc01875c06c1e749069124924924924924924924924924c4924e686a3561e5c681870406c2656946d28d18598414414694594414616510517426906089726128c582b0600656e12530092528092424c9244489243889248241622005b1281e9458195964c28a20905945124b20a2496614492c980f4a6c258cb0810940caca64924924924924924924935b480694921ec990488860ac6001a3020656cfb55550a555542555549006c4881a3060e55c925185945945145165120a3482c881f30a01c4320b66803cb25034763aaa32aaaccaaaaa880c41b03469db2a282cacbaaa025203032c441d8b5ead4aafeaa808244a50748900cb352f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom70 : ∀ r ∈ AtlasPacked.projected data70, LocalSafe 43460 46176 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data71 : Nat := 0x1674aaaaaaaaaaaaaaaaaaaaaaaaaa75b6030f900d87d0344ffb5122492492492492534d209324924924924925a69700d64d8311aa030fb40d84e2512892592c964b24944a25128925128944a3090487072b1c351a4030f180d84dab332aaceaab33aaeccaabb2aacae1b4a500c3bb0360f5a25b64a489a0949130425225b64a489c2149131a89a41816217089706128d702b0a206576705825229128950b04b86b30139148b64d64025c8588be2695588979a128c083b18e06576585165166104104145144105904105144105926128cf05886c16c58019598558155b955a955a955ad550904082026cc5819576492ca24925184924b209249651849288f13306c1588d0346940caca6aaaaaaaaaaaaaaaa874320911000d181032ae794892892a128129924024026324bb114a2c1c4120b66440d1c924930b30a28a28a289249451859102a61905b3401059281a391ee2155555555bae561e91101887206c5bb2496d210124924948200f64ac2c48a0f4c0c0cb45ead2aafaaaa08244a50348900cb352f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom71 : ∀ r ∈ AtlasPacked.projected data71, LocalSafe 46176 49062 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data72 : Nat := 0x29925b24b44a68940935126225024ca496895092812622577434f5c3cbfe0f46d80c3e403617fdf2aaaaaaaaaa77d2aaaaaaaaabd461b4aa8143ed0360f89253a944a924925c402ad12492930804992492ea42505a920b10b44d2a307621c0cadda1125a0c94c424a48126388921824a55926a4c935709a5141622684a3a60ec480195bad12a025284b04940941929125225244804970978925a971b314c6d9d1032b33825929148964805825129100984b04a2522012e42c44c17677c3d2c7032b32aaaacc88cccccc8c8cccccccbe1366c00caac2498092494c92494892496892498d9249100158920911400d18b032b2caa32aac8aaaa2aaacaaaa340d1a5032aa994912402486498e125224a4490c920808a5501e5a605b380068e4f29125125126024b24c24b849649842298581889006c4881a3924924946945965124924924b30a2791540817308024b3a0362940d1d8f712aaaaaaaaad72b0c48880c4390362ddaab556aaaab4354d4881b680c0cb35f2bab2a2b2a940d2050764901cb3520000515b84b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom72 : ∀ r ∈ AtlasPacked.projected data72, LocalSafe 49062 52128 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data73 : Nat := 0x96494c92d125925324b44964954929124224c24a0498892642d9570f2ff8311b6030f900d85fe4a0104492505292494da88925a6822494804c924c4e0659950b11bc258c6134a2c0cade2492824d28492490d0083249249812010249249091d112e482c4241b661c0cacda112530492802484c12626492102490992534492850588ca2ecd707a52006566b44948948929125025324a6496c94c92c1264248c0b114c4d9970963440caccf2cb2d2cb2b2cb4b2eb6b28a6ae42044c13671c0cabcaaaaaaaaaa333323233333332f84d9b0032ab0925824925424924a24924a2492482492492091100158d003462c0cacb24a4c92942494c9254a4950124864920c08a5781e5a583888a16cc681a3b4c94c93512542494492d1253248449240252b203110c0d8a8082d000d1d9ebab2baaaaca8acab2b200d88b0310440d1b92aaaa33baaaaaaaaaca0092ce80d8a50346e3b5092492492492492492d2561291103884e0659c81b18ec92494a324924924b02055a200964a00d203032d17b04924a4912492e120f2e803da020712940d245200004ed484b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom73 : ∀ r ∈ AtlasPacked.projected data73, LocalSafe 52128 55386 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data74 : Nat := 0x984968928926124c24b2494492092d924124a24a449a4935c3cbfe0946d8143de032b900d85fe490104492505012494da64924a6a12492804092484542c46f0b63183d28b032b38924909348924924848250924924a49244924925a4b43d2920b10904d987032b368ab52ae4abeab52afeab6aad2af944d98a0810400cabd68928925125424a24944948929125125024b6492e266060488a626ce8819599c92c944944b25925928964984c24c251289209902662607b39a068e38195995555555555555546446764465b02b126068d80195784929864924b401249214c492686a12494ca08a5240e20805b3641e5a001b1a0068f5926a2492d124b8492912494892422495142d9cb03106c0d8bc082c340d1da64a249ac925924c24944929124c249142e6140496640622181b180068ecf24924924924924a4986928c34932422cc884a3160622401b192494c92192628494c929a24a8494203cc360f48a00c43a0363238d34d269a2cba8adc4d33a0b649c0cb376aaac2aaaaaa2803480c0cb25feaaad4aaae50453820312940d235200004ed484b0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom74 : ∀ r ∈ AtlasPacked.projected data74, LocalSafe 55386 58847 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data75 : Nat := 0x148948948a48a44844b44c44c45345824026026025825c2cd85886416c6f89a5bc06567f54e15562d555aa555aa555a255562a1021c09b3160655f1554ae5555568a55555ab955555a241221207b30e0655ed155c558556d558552554955e556982b19a068c801957ae56551575455156565595457552e2660181a3a20655e75759554555165551755596555721222681a38e0655e529225264908929125024b0490c921824464b3c0e21f05b3301658981a398492d044924a69124931a24924c4c924929c8a988006c590416a0068e59ffffffffffe0db8a64a24924925124a24964924924c24950125a181b1640622001a393c924924924924924971a4836924c906b35a1890581889006c64925324a4492992542494892a1249b174a801cb280310e80d8c8e8a45229904a2612c9a4825b87a6221625583a4741ec938196aec9ab124a10929b249828453080f68643cbab0712801d928034997fffffd05b852f
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom75 : ∀ r ∈ AtlasPacked.projected data75, LocalSafe 58847 62524 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def data76 : Nat := 0x1c535859414d716969754535858505e5641ec4d8588bc1655ff2498812492428492496d124924b4492492da24924a2a202380cb28c1e94581959c5556b55555562555555ae5555558908884846cc381957b4556555155a55755595575565559a1e8e989b1200655eb55954555595455555565555556706a5a206556755555545555655555555955559a0e8e38195597ffffffffffff12dc61fffffffffffbeb7167ffffffffff796e29aaaaacaaaaaaaaaaaaaac80c4400746a7fffffffffd9db892b2ab2acab6ab2ad2a9b1d4aa00c43a0362e3800004edb852d
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem geom76 : ∀ r ∈ AtlasPacked.projected data76, LocalSafe 62524 63246 r :=
  AtlasPacked.packedCheck_sound (by decide) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def dictionary : Nat := 0xa142850a142850a1440142850a142850a1420002850a142850a1430000430a142850a1420000356a142850a14200002b0a142850a14200000b0a142850a1420000050a142850a1450000050a142850a1440000050a142850a1430000050a142850a142000000c2142850a1430000008e142850a14300000086142850a14300000086142850a1420000007a142850a14200000076142850a14400000076142850a1420000005e142850a1440000005e142850a14200000056ac2850a14200000056142850a142000000522c2850a1420000004a142850a14200000026142850a14200000022142850a14300000022142850a142000000162c58b0a14400000016142850a1420000000a142850a14b0000000a142850a1480000000a142850a1470000000a142850a1460000000a142850a1450000000a142850a1440000000a142850a1430000000a142850a1420000000166ca50a1420000000165e850a1420000000165a850a142000000014e1850a142000000014c2850a143000000013cb850a144000000013c5850a144000000013c2850a14500000001242850a14300000001242850a142000000011c8850a142000000011c2850a144000000010e1a50a142000000010e1850a146000000010e1850a143000000010e1850a142000000010dd850a142000000010da850a143000000010d5850a142000000010c8850a144000000010c68d0a142000000010c2850a145000000010c2850a144000000010c2850a143000000010c2850a14200000000f5ebb1a14200000000f5e850a14400000000f5a850a14200000000f55850a14300000000f52850a14200000000f46850a14300000000f45850a14300000000f42850a14500000000f42850a14400000000f42850a14300000000f42850a14200000000ec6850a14200000000ec2850a14600000000ec2850a14500000000ec2850a14400000000ec2850a14300000000ec2850a14200000000d5a850a14700000000d5a850a14200000000d52850a14200000000d4b850a14200000000d468d0a14300000000d42850a14500000000d42850a14400000000d42850a14200000000bd7ab0a14200000000bc2850a14500000000bc2850a14300000000bc2850a14200000000ad5ab0a14200000000ad5a50a14300000000ad5850a14800000000ad5850a14300000000ad2850a14200000000acb850a14200000000ac8850a14200000000ac5850a14200000000ac2850a14300000000ac2850a14200000000a54910a14300000000a42850a14300000000a42850a14200000000952a50a1430000000094e850a1420000000094b850a14300000000945850a14200000000942850a14500000000942850a14400000000942850a14300000000942850a142000000007cf8b0a147000000007c2850a146000000007c2850a145000000007c2850a1420000000074e850a1440000000074b850a14200000000742850a145000000005c2850a143000000004c9930a143000000004c2850a146000000004c2850a144000000004c2850a14300000000448850a143000000003468b0a14400000000346850a14700000000346850a142000000003458b0a14200000000342850a143000000002c5850a143000000002c2850a144000000002c2850a14300000000142850a14a00000000142850a14800000000142850a14700000000142850a14600000000142850a14500000000142850a14400000000030d90a14200000000030d30a14200000000030a50a14600000000030930a14300000000030850a14800000000030850a14600000000030850a14500000000030850a14400000000030850a1430000000002cd9161420000000002cd90a1420000000002cbd0a1420000000002c8b0a1430000000002c8b0a1420000000002c850a1440000000002c850a1430000000002c850a14200000000029b50a14400000000029b50a14200000000029a50a14300000000029a50a14200000000029850a14300000000029850a14200000000027b51a14400000000027a90a14300000000027a54a14200000000027a50a143000000000279f0a14200000000024c98614400000000024ab0a14300000000024910a14200000000024850a14500000000024850a14400000000024850a14300000000023bd0a14300000000023bd0a14200000000023a50a14200000000023850a14300000000021c36a14300000000021c34a14200000000021c31a14200000000021c30a14800000000021c30a14600000000021c30a14400000000021c30a14200000000021bd0a14400000000021bd0a14200000000021bb0a14200000000021b54a14200000000021b51614400000000021b50a14500000000021b50a14300000000021b50a14200000000021af0a14500000000021af0a14400000000021ab0a14500000000021ab0a14300000000021ab0a14200000000021a90a14300000000021a90a14200000000021a54a14300000000021a50a14300000000021a50a14200000000021912214400000000021910a142000000000218d1a144000000000218d1a142000000000218d0a143000000000218d0a142000000000218b0a143000000000218b0a14200000000021850a14800000000021850a14600000000021850a14500000000021850a14400000000021850a1430000000001ebd2e1440000000001ebd0a1450000000001ebd0a1440000000001ebd0a1420000000001ebb161440000000001eb50a1440000000001eb50a1430000000001eb50a1420000000001eab0a1440000000001eab0a1430000000001eab0a1420000000001ea54a1420000000001ea50a1460000000001ea50a1440000000001ea50a1430000000001ea50a1420000000001e9f3e1420000000001e9f0a1450000000001e972e1430000000001e970a1430000000001e930a1440000000001e910a1430000000001e8d0a1440000000001e8d0a1430000000001e8d0a1420000000001e8b162c30000000001e8b0a1460000000001e8b0a1420000000001e850a1470000000001e850a1460000000001e850a1450000000001e850a1440000000001e850a1430000000001dbb563440000000001dbb0a1450000000001dbb0a1420000000001dab0a1430000000001da54a1420000000001da51a1420000000001da50a1420000000001d8d0a1420000000001d850a1470000000001d850a1450000000001d850a1440000000001ab56a1440000000001ab54a1430000000001ab54a1420000000001ab5162c30000000001ab50a1440000000001ab50a1430000000001ab50a1420000000001aaf0a1450000000001aab162c30000000001aab0a1450000000001aab0a1430000000001aab0a1420000000001aa90a1440000000001aa50a1440000000001aa50a1430000000001aa50a1420000000001a970a1450000000001a970a1420000000001a8d0a1430000000001a8d0a1420000000001a8b161420000000001a8b0a1430000000001a8b0a1420000000001a850a1480000000001a850a1460000000001a850a1450000000001a850a1440000000001a850a14300000000017af2614300000000017af1a34300000000017af1614200000000017af0a14700000000017af0a14300000000017af0a14200000000017ab4a14200000000017ab0a14400000000017a90a14500000000017a90a142000000000178d0a142000000000178b0a14300000000017850a14500000000017850a14400000000015ab5614300000000015ab4a14300000000015ab2214200000000015ab1a14300000000015ab0a14400000000015ab0a14300000000015ab0a14200000000015a50a14500000000015a50a14300000000015a50a142000000000159f26143000000000159d1a142000000000159d0a14300000000015970a14300000000015970a14200000000015930a14300000000015910a142000000000158d0a146000000000158b162c4000000000158b162c3000000000158b16142000000000158b0a145000000000158b0a14200000000015850a14700000000015850a14500000000015850a14400000000015850a14300000000014a95214500000000014a90a14200000000014a5162c300000000014a50a14200000000014930a14300000000014910a144000000000148b162c5000000000148b0a14300000000014850a14600000000014850a14500000000014850a14400000000012a54a14300000000012a52e14300000000012a52614800000000012a50a14500000000012a50a14400000000012a50a14300000000012a50a142000000000129f0a14200000000012970a14500000000012970a14300000000012970a14200000000012930a14200000000012910a145000000000128d16142000000000128d0a143000000000128b162c5000000000128b0a147000000000128b0a14300000000012850a14800000000012850a14600000000012850a14500000000012850a1440000000000f9f0a1420000000000f8d0a1420000000000e9d0a1470000000000e9d0a1430000000000e9d0a1420000000000e8b0a1440000000000e850a1460000000000e850a1440000000000b972e1440000000000b972e1420000000000b97161420000000000b970a1430000000000b970a1420000000000b8d1a3440000000000b8b161440000000000b850a14800000000009931614200000000009910a14300000000009850a14500000000008910a14600000000008910a14400000000008910a143000000000088d0a147000000000088d0a144000000000088b0a14600000000008850a14600000000008850a145000000000068d1a143000000000068d16143000000000068d0a14400000000006850a146000000000058b0a146000000000058b0a14400000000005850a14700000000005850a14600000000005850a14500000000002850a14c00000000002850a14b00000000002850a14a00000000002850a14900000000002850a14800000000002850a14700000000002850a14600000000000618e14600000000000618614300000000000617a14500000000000615e14300000000000615614400000000000615614300000000000614a14300000000000614a14200000000000613e7c400000000000612214300000000000611a34300000000000611a14800000000000610a14b00000000000610a14900000000000610a14700000000000610a14600000000000610a14500000000000597614600000000000596a14400000000000596a14300000000000594a14700000000000594a14400000000000594a14300000000000594a1420000000000059162c300000000000590a14500000000000537a14300000000000537614300000000000536a4c400000000000536a14500000000000536a14300000000000535e1440000000000053562c400000000000535614300000000000534a14500000000000533e14200000000000533a14200000000000531614900000000000531614400000000000530a147000000000004f862c3000000000004f7a143000000000004f6a147000000000004f56144000000000004f56143000000000004f4a143000000000004f4a142000000000004f3a142000000000004f0a145000000000004992ac700000000000499214a00000000000499214300000000000498614400000000000497a14300000000000496a14300000000000495614600000000000494a14300000000000494a14200000000000492e14700000000000491614900000000000490a14800000000000490a14700000000000490a14500000000000478e14300000000000477a14400000000000476a14400000000000476a14300000000000475614600000000000474a14200000000000471a34300000000000470a14800000000000470a1450000000000043863450000000000043862c500000000000438614800000000000438614600000000000438614500000000000438614400000000000438614300000000000437a2c600000000000437a14600000000000437a14500000000000437a14400000000000437a14300000000000437614600000000000437614400000000000436a34500000000000436a14400000000000436a1430000000000043564c50000000000043562c50000000000043562c400000000000435614600000000000435614500000000000435614400000000000435614300000000000435214400000000000435214300000000000434a14700000000000434a14500000000000434a14400000000000434a14300000000000434a14200000000000433e14600000000000433a14400000000000433a14300000000000432e44400000000000432e2c300000000000432e14300000000000432614500000000000432614400000000000432234600000000000432214400000000000431a14400000000000431614500000000000431614400000000000430a14900000000000430a14800000000000430a14700000000000430a14600000000000430a145000000000003d7a5c8000000000003d7a146000000000003d7a145000000000003d7a144000000000003d7a143000000000003d76144000000000003d6a5c4000000000003d6a444000000000003d6a147000000000003d6a146000000000003d6a145000000000003d6a144000000000003d6a143000000000003d5e147000000000003d56146000000000003d56144000000000003d56143000000000003d4a2c6000000000003d4a2c3000000000003d4a146000000000003d4a145000000000003d4a144000000000003d4a143000000000003d4a142000000000003d3e7c4000000000003d3e143000000000003d3a744000000000003d2e148000000000003d26144000000000003d22444000000000003d22144000000000003d22143000000000003d162c3000000000003d16145000000000003d16144000000000003d0a14b000000000003d0a149000000000003d0a148000000000003d0a147000000000003d0a146000000000003d0a145000000000003b762c3000000000003b76144000000000003b76143000000000003b6a2c4000000000003b6a143000000000003b5e146000000000003b5e144000000000003b5e143000000000003b56343000000000003b52144000000000003b52143000000000003b4a945000000000003b4a144000000000003b4a143000000000003b3e143000000000003b3a146000000000003b222c3000000000003b22144000000000003b0a149000000000003b0a147000000000003b0a14600000000000356ad4700000000000356a44400000000000356a14900000000000356a14700000000000356a14500000000000356a14400000000000356a14300000000000355e74400000000000355e1430000000000035562c500000000000355614600000000000355614500000000000355614400000000000355614300000000000355214500000000000355214400000000000355214300000000000354a94500000000000354a34500000000000354a34300000000000354a2c300000000000354a14800000000000354a14600000000000354a14500000000000354a14400000000000354a14300000000000354a14200000000000353e2c400000000000353e14400000000000353e14300000000000352e14700000000000352e1450000000000035264c400000000000352614500000000000352244500000000000352244400000000000352214500000000000352214400000000000351a34400000000000351a14600000000000351a14500000000000351a14400000000000351614700000000000351614500000000000351614400000000000350a14b00000000000350a14a00000000000350a14800000000000350a14700000000000350a14600000000000350a145000000000002f5e144000000000002f5e143000000000002f564c6000000000002f56147000000000002f56145000000000002f56144000000000002f52147000000000002f52143000000000002f4a146000000000002f4a144000000000002f2e143000000000002f26144000000000002f22147000000000002f1a144000000000002f16145000000000002f0a146000000000002f0a145000000000002b56947000000000002b56945000000000002b56446000000000002b56349000000000002b562c3000000000002b5614a000000000002b56146000000000002b56145000000000002b56144000000000002b56143000000000002b52144000000000002b4a343000000000002b4a2c6000000000002b4a148000000000002b4a146000000000002b4a145000000000002b4a144000000000002b4a143000000000002b3e144000000000002b2e144000000000002b264c4000000000002b262c3000000000002b26144000000000002b222c3000000000002b1a2c5000000000002b1a149000000000002b1a146000000000002b1a145000000000002b162c4000000000002b16146000000000002b16145000000000002b0a14a000000000002b0a149000000000002b0a148000000000002b0a147000000000002b0a14600000000000295214400000000000295214300000000000294a14400000000000293e14400000000000292614500000000000291a3450000000000029162c500000000000290a14800000000000290a14700000000000290a14600000000000254a94800000000000254a94700000000000254a74500000000000254a34600000000000254a34300000000000254a2c400000000000254a14900000000000254a14800000000000254a14700000000000254a14600000000000254a14500000000000254a14400000000000254a14300000000000253a44500000000000253a14700000000000253a14400000000000252e2c300000000000252e14800000000000252614500000000000252614400000000000252244400000000000251a34600000000000251a34400000000000251a14700000000000251a14500000000000251614600000000000250a14a00000000000250a14900000000000250a14800000000000250a14700000000000250a146000000000001f16146000000000001f0a147000000000001f0a146000000000001d3a146000000000001d3a144000000000001d26145000000000001d22145000000000001d0a148000000000001d0a14700000000000172e14500000000000172e1440000000000013264c90000000000013264c500000000000132214500000000000112244500000000000112244400000000000112234700000000000112214800000000000112214600000000000110a148000000000000d1a345000000000000d1a149000000000000d1a148000000000000d0a14a000000000000b162c7000000000000b16147000000000000b0a14900000000000050a14d00000000000050a14c00000000000050a14b00000000000050a14a00000000000050a1490000000000000c384b0000000000000c32470000000000000c2f490000000000000c2f460000000000000c2d450000000000000c2bc60000000000000c29450000000000000c23470000000000000c23460000000000000c22c60000000000000c214a0000000000000c21490000000000000c21480000000000000c21470000000000000b2f450000000000000b2d490000000000000b2d450000000000000b2ac50000000000000b29470000000000000b29450000000000000b27460000000000000b21470000000000000a73c70000000000000a6f480000000000000a6f450000000000000a6ac70000000000000a69450000000000000a65c50000000000000a614b0000000000000a614a0000000000000a61480000000000000a614700000000000009f0c900000000000009eac800000000000009eac500000000000009e94900000000000009e94800000000000009e94600000000000009e14b000000000000092f45000000000000092d47000000000000092d46000000000000092d45000000000000092ac50000000000000929460000000000000927c50000000000000922c70000000000000922c600000000000009214800000000000008f0c600000000000008ef4500000000000008ed4500000000000008eac700000000000008e94500000000000008e74500000000000008e14b00000000000008e14900000000000008e14800000000000008e1470000000000000870cb0000000000000870ca0000000000000870c90000000000000870c80000000000000870c70000000000000870c6000000000000086f4a000000000000086f48000000000000086f46000000000000086f45000000000000086ec9000000000000086ec6000000000000086ec5000000000000086d49000000000000086d48000000000000086d47000000000000086d46000000000000086d45000000000000086bc6000000000000086bc5000000000000086ac8000000000000086ac7000000000000086ac6000000000000086ac50000000000000869480000000000000869470000000000000869460000000000000869450000000000000867450000000000000865c60000000000000864c60000000000000864470000000000000863470000000000000863460000000000000862cb0000000000000862ca0000000000000862c700000000000008614c00000000000008614b00000000000008614a00000000000008614900000000000008614800000000000008614700000000000007af4800000000000007af4700000000000007af4600000000000007af4500000000000007aec500000000000007ad4800000000000007ad4700000000000007ad4600000000000007ad4500000000000007abc600000000000007abc500000000000007aac800000000000007aac700000000000007aac600000000000007aac500000000000007aa4700000000000007aa4500000000000007a94900000000000007a94800000000000007a94600000000000007a94500000000000007a74800000000000007a74700000000000007a74500000000000007a5c700000000000007a4c600000000000007a44600000000000007a2c700000000000007a14c00000000000007a14a00000000000007a14900000000000007a14800000000000007a147000000000000076ec7000000000000076ec5000000000000076d45000000000000076bc5000000000000076ac6000000000000076ac5000000000000076a49000000000000076a46000000000000076a450000000000000769480000000000000769460000000000000769450000000000000763460000000000000762c700000000000007614c00000000000007614900000000000007614800000000000006ad4a00000000000006ad4800000000000006ad4700000000000006ad4600000000000006ad4500000000000006abc700000000000006aac800000000000006aac700000000000006aac600000000000006aac500000000000006aa4600000000000006aa4500000000000006a94a00000000000006a94800000000000006a94700000000000006a94600000000000006a94500000000000006a74500000000000006a5c600000000000006a4ca00000000000006a4c700000000000006a4c600000000000006a44800000000000006a2c900000000000006a2c700000000000006a14d00000000000006a14c00000000000006a14b00000000000006a14a00000000000006a14900000000000006a14800000000000005ebc600000000000005ebc500000000000005eac600000000000005eac500000000000005ea4800000000000005ea4600000000000005ea4500000000000005e94a00000000000005e94600000000000005e14c00000000000005e14b00000000000005e14a00000000000005e14900000000000005e148000000000000056ac8000000000000056ac7000000000000056ac6000000000000056ac5000000000000056a46000000000000056a450000000000000569490000000000000569480000000000000569470000000000000569460000000000000569450000000000000567490000000000000565c70000000000000565c60000000000000564460000000000000562c90000000000000562c700000000000005614d00000000000005614c00000000000005614b00000000000005614a000000000000056149000000000000056148000000000000052a47000000000000052a4600000000000005294800000000000005294500000000000005214900000000000004a94b00000000000004a94a00000000000004a94900000000000004a94800000000000004a94700000000000004a94600000000000004a94500000000000004a74800000000000004a5c800000000000004a5c700000000000004a4c800000000000004a44a00000000000004a44800000000000004a2ca00000000000004a2c900000000000004a2c800000000000004a14c00000000000004a14b00000000000004a14a00000000000004a14900000000000004a14800000000000003e7c700000000000003e7c600000000000003e4c700000000000003e14c00000000000003e14900000000000003e14800000000000003a74700000000000003a74600000000000003a2c800000000000002e5c800000000000002e5c700000000000002e4c800000000000002e44900000000000002e44700000000000002e14900000000000002634900000000000002614c00000000000002244900000000000002214d00000000000002214b00000000000002214a00000000000001a14c00000000000001a14b00000000000001a14a0000000000000162cb00000000000001614c00000000000001614b00000000000001614a00000000000000a14f00000000000000a14e00000000000000a14d00000000000000a14c00000000000000a14b00000000000000184f00000000000000184b00000000000000184900000000000000164b00000000000000164a0000000000000014ca0000000000000014c90000000000000013cc0000000000000013cb0000000000000013ca00000000000000124a0000000000000011ce0000000000000011ca0000000000000010ce0000000000000010cd0000000000000010cc0000000000000010cb0000000000000010ca000000000000000f4f000000000000000f4d000000000000000f4c000000000000000f4b000000000000000f4a000000000000000ecf000000000000000eca000000000000000d4e000000000000000d4d000000000000000d4c000000000000000d4b000000000000000d4a000000000000000bcc000000000000000bcb000000000000000bca000000000000000acf000000000000000ace000000000000000acd000000000000000acc000000000000000acb000000000000000aca000000000000000a4e000000000000000a4c000000000000000a4b00000000000000094d00000000000000094c00000000000000094b0000000000000007cd0000000000000007cc0000000000000007cb00000000000000074f00000000000000074c00000000000000074b0000000000000004cd0000000000000004cc00000000000000044f00000000000000044e00000000000000044d00000000000000044c00000000000000034d0000000000000002ce0000000000000002cd0000000000000002cc00000000000000015000000000000000014f00000000000000014e00000000000000014d000000000000000017000000000000000015000000000000000014000000000000000013000000000000000012000000000000000011000000000000000010
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def witnessWord (code : Nat) : Nat :=
  code % (1 <<< 16) +
    (((dictionary >>> (72*((code >>> 16) % (1 <<< 11)))) % (1 <<< 72)) <<< 20)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def decodeFix (width : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, prev, tape =>
    let n := prev+tape%(1 <<< width)
    let w := tape >>> width
    let row := n + (witnessWord w <<< 34) + (witnessWord (w >>> 27) <<< 162)
    row :: decodeFix width k n (w >>> 54)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix071 : List Nat := decodeFix 25 35 2689834145 0x128372022851bbf95779de83482f000500912f32400b181b011ce34b2b22bc23a400c058000666c20c5c14b084e3a545cb13f8185436017a051bf2c3713d42c019fc0e2d5e2b24fb3000448cf6c1f84401bf052011b142d718010aa58a8114b2050519a901c8082012afb3c3a2ea0904cd00d082e4aba7081159d9010e19ac724e78b952c701b72baffa09d052565c03ced0a64c0b601d4748015c582e050d82c349f8528626ea1e11822f1d700f127e5fb3f715bc7a20e2c63301e2480796744002da55df820c3f6c2402121b04fa460817133800503c1d388f007c681605723c0d4478e08524a00c0c5e399e0f0037c3180093aaf0f4000169ac7002c1a0bef1d9054439806dc7b6df554608602700e7c297c12cf00525a200598fa22a16f83e183207bc084a502c8283c07e1b860044e55b0107000417e8bd670e8380cb16c816304fbe107a03c18d803fc1f0bf309a00b46280116000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix072 : List Nat := decodeFix 25 40 2911514378 0x21c0c6c98008188626bc898398424854f2e299a9270f31b8c15031e5673003035e44c00bc2bb29410c25b713843eceb8432f4c1bbd9e02e150ca2b86c813524a00080055b933c053d77e05240e23b058e05c465006bc8540342580fe14680740fc85a40b1a50928205409c3cda4a068858e059007c8a80200e948f801d411d01e8b80f581881e48394230048e563d019132b4a8ba5b09af094129e0b957101e0666bc809cc112a220ac201d0480b39c5f6a9ab0099049009223c31f2f207581540bca0b98a126e00425bc007862f6c425c43d84303fb06ce485a5016ba600165100d17b260d361720a9208da0b58e083a01c0ebc900a68600594a1d01568bbf2859e009495600361b34d28a916f826a098a09f0b744a0cd83d4171892179e38472756384579971e7d72807097400041170fc15f14f186c12a838dfc335e038e8940715192a2850c0a221b000c03f750d0484332c804ec359bd72b1012e3bc0022632b021bc0aa68bc0b18179bc8c4c3659c28181a0288b99f81359f5006e0f7bafa7a06da236004e000000 ++ decodeFix 25 40 3069221081 0x6e010aafc0054608eda7740a39f180020312330890550b3e08d41c164307703b3378023252fa1349c279a3081f347465323940bf1d5805602799a85b00a2023009110fd4a9bb00924c2001a923a2470e1afa1a416c062acbaf007e70a48c01a1381316a00762d600995042c114010ab28e1842234e1f03614ca984261c7b1c9220c0fd04b0145835c6d04784f706e08910e86fe31416be1e8059769f25a5820c46810020c2468b80b00fb1670049a5bda717381163d001e319952110f14d109021a23dcad67721bcc5003025e6eb9280c1adc5f01fb8b64edd22051e09803f62097690ca045b62605225c3c9d1ee273f04c23c803fdb6cf01f39400257023db59e801018fa017613b27610c09c66c80df26466a149210f44b40a94184872674082d1d00e080dbc30a881edb8500b16e5cf39bf01ea6b8010e1a17d138810a20240fec4f2ee313c3d095b81d78b911a45400662b3008611950f8330df0076041e9dcb6930a0ed845819195628f8624198c2b81eb18f0870f1821300002191b941d14905a13000656000000 ++ decodeFix 23 4 3271063430 0x7a00fe40101602b3aa78e405be32407961778ad1b814411a020a5c42410e432a0c983c5000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix073 : List Nat := decodeFix 25 40 3294355172 0x648223a6b03e001704a885c0ff5fe803785613d8e6878b83400b5397e843ec0b5732c03551909b852e03f058001293bba0c0219634afa8601629c6c3b827208301641f171fa9a0b372780bd01b92e58280cfc3e414f846f932b2416480400d003f204d2f82d21f2046e001a5513b038653803580ad9107ac1e3279020e4ae9f90a1c1918920079a79b8b19083518a80509449b0987d024f69000001c33a74c40c5c1e00c44f0803a3c80ec818813fb02e3d57906d63b50a8c1ac26fbd2029079600ba0efefb6260d284e4042d08f21c3745299b1806989fe8755c043aac202e850de47b1307a9350017816dbad06e23b49382d68874038bcc20211b014d297e6e8af80f833d00fd24734eac905c3038038646adde628123cbf013c4133bd83e42e107c843db0a791193807895f009e12c6210371b7c49c146c56ca991b2011025800a8af21c801c0c945c00928012d0811025691a02d20132d20b6087d47e059e44105723c0f5ccf0146c0d9c1a80c0634e180791971cb5c2918628a1d991e6d27bd9221d5c424fa000000 ++ decodeFix 25 32 3496283306 0x11e07b2b800b188e0bccdf820100700b74ce5880988237406006e52df942c438ce57063c89314a3090630a100b9e8132f8a57c1d453083321282a5804033b17f01bc3ac093a260540036061ae98d2b62c05b60dc036ce9569ed9c0e5c53804bf4bc2cc6107931130b5921cfed2360b8e6c6117cce2c928241a18f1c25a4c3e23258c57211b08538858e358b01208bd020b1393b31f701791d60272be133466a0f580a412f0ab52d457c0a104200571222cb148816a130010113c231c3c09150ee0e6e1ef1477a428ece182f0ca3a72aa740a9de8007d0651540da80c3a4e01050ddf7640401e5750017011dd6801e01d4df402d473f2660ac3bb215843e16df81564833a82705a804f6382c776977a2e36a763fbc8520790468019c271fb0eb852961b010b8dc8954af831727804711e4a11836025835200b0000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix074 : List Nat := decodeFix 25 40 3707616482 0x196165c3540544b3dc903e81039cb01e58d45b7895817e44501064fdaa3bf60d101301164f22b3980816e66e82d7032d9786443930c104f60152c062804840a800a70b73b70ed169d048145e00321f44a18886280e10e1dced08027f069007e170b8e4c987c40550bf747b20f0fb0b8d0b0127e13695f7a217e80d82d0453ce20f406c2e288150882f75842043644b068937d44f9e703907b200042375fd7d80dece48010d95ad881c00ae43f801c8a6a5c9570125ad100ebb97b2e12a02911d403761d4bdf3880bd42a414dd24236000425dde8829501276c94f02b842f0410072f9d9e8057e66202dc2c26ec53e359c7785a6de7d8a4f4053313f874616ec030130a5e0220b43334d9a1a202a630e013256d10b0fe16da67c2448f6a51e5ec07857680c208a24a9fe0d5e33d13294a13d0bd0048819201909e86f216a0220d94037412240c3c00e2824006b9308ed0b680fd1db006746d6b9b840483042072c09fe3a4fc15b61442638f532a490c34cc43820cb4db524fc8bd282a16a57853342cd08f849206b0000000 ++ decodeFix 26 38 3961623977 0x5901226d8c1a302ea9d97dc06f425c001447ab1f0964a669e036e4237dc509003aa71002a807498e49e10fe37816ca0f6ea118806380a80472099db123613549d01654436bc06c6172ed8c1ad45216cd0d20d96f4007d0311c7f05421748980914496b153c6007644800b80c279c52a0c16500102c79a0d98b204608d8063c7a285d010080cfc807304baa9d54e0454000025429136c37a0870a880528527b142e001d45b0032027531f5b4095222c01a43905f48808c38010e04c543bcd170142a6e8125c0473b28a0039a93801bc0849d249c1c3457c066845935738e15f202c1dcc2c577c62e294c93809f00c5aa85121cc69482e58035da22d00a22e38021055ecd87a01762260129045a0fb07c04b01a4069c0d3dee2be373a5045b400fb9ee20412aa09021dc09f8bb0540c329381730299cdc4560df83a812f02322c682408f6e70018420a2974c008107ec071c6914cd5f0050865404b8baa8480122bb6b5c1e394d431d2f81bc0f441f48583bff2c00cd62a81984000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix075 : List Nat := decodeFix 25 40 4183968938 0x63403e6f680070474a87014d5b4611896f3e924c6005d8b9809ce26216ec36055d00000be1008ed0621cd8bcc0d1824e52c6440cecea014d8e56ec07d86f880009245560292ab042c44405d831d406620021c59801441ed04a7940d8192005790065cd57824f0e401640ed505824092762a09b44dcdab03815381b022590a639a94c5315c20733900ed812707e39500c055975372f1019f70a001eea26d65901faa93c24a83f109ebace58cbb8334952c25152832cc39061301cf352780e6159804fd1215b94ea22c10dc2ac881b3ca9f407cd7d000e0199eb415005ab0700480fb47688904944ce019658097409a1936a80049110d5c42581664dd00dcc5f8c892d022a048028b08f881ac80bd55580550ddd5d378427ec52404b0e98ac420c0d50e101208bf6bf901066c81d028602018ba8e0a1d75e031e302c2b0d202420a80150244e48024d5381b910d845ad414e000732000042ad45f8c2008a4b200aea01b1d062072901c012c25c5727241c361e81a01d566ec3f818db25018405e7058480da718a134e000000 ++ decodeFix 26 40 4419179858 0x55212243901bb432ac7e88606504680268596d0c2c013eee1016a03c38342740fce6181b9447cd514a00b280880e511630eb82e026a9b4045422ba7418a014af4400942cecfb7ec0d6620c06a61bef5f4c20dc0fbc0cf4b64e791060dec0dc0bd870d4d27a0416200055c406214841e0b22dc4023823f7300100b08dc0023883b19764a069023c08d435e2ba7d80884a900b4040d5cb17c0be8fd8086c0a782f8a012507e00514082d311b20f16784050410476f40405302440a1c1a491b1d8076ce7408d876dbb612c02164bc01d00b586067e418314057b8f499d703619ce06c0068d519b32c0066c0e8000ca8f2e87c00146d9001588b097774853be0d8647c50b4ee1520e3077808607155397a41f960d817f9361cf43220bb714009840837723e625261202fe4b49edf15211a025813880621ab4f40ae8aec0bd04a77d14561be49dc2b3447e99e4c001ae2f800e86cb8bf5e40332ab402305ae34f5060c84000083c6f605711e06763b402ec4a5e788a00b830cc045004459257c04b2fa80330ba4d616e605aa0c403e8000000 ++ decodeFix 23 7 4693917539 0x33c0b9467a0816bf8e8525011fa1100cd0f76e10605f401889c6bb3dc65241bca7800a96416e48ff0334076040228ea695a82248360149cc2b088f80198540006000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix076 : List Nat := decodeFix 25 40 4723317296 0x2a209860c407d83ed3b4b2049b908866221032058282d79900062329a754361e0844e13705822490f00d3cc0410114e73465b01ca16e029504aa5107d0143bae011a28d403010072f1b80b3a3fbf1f05615223c0151071fbfe9e444222601f38264c180401103c1002d65874f0a810e5006063483088044e47cf07819e941931e67c2d1906045c80558246d8a1d36d07380a6561c200e1c06c1b2c2eedad2a8050ab0c006045a7a01201ce93c82fd1cb7500b8812298b01875ae190301038885c03f04a9e0e5928d1e57ca8f52d2d2c00022dc1b03a4086e6747503bf3f6070425f15e06105247cc076212523864e10968dc1ac409583ef3c4c15ec88ba981f5e4fe015d94c01ce1fd1b723d15961bc22066e03ca4041e482780d1029e4ee89834289f066b81462b05603338c0059a3f1ecd97a00d615e0039d20a583be089240405f08987230d8359d2a023451e23501402bc2cb02456798c1961091c2400a386e730008635c64242070a165ce120437c4183f6910a9d815061d39b0b0a1a40992f206cd12e041a000000 ++ decodeFix 26 40 4977201953 0x5b6103a408138a80f10146604d818403e4123a5c210072c85c03f00ef5e67a225568f420f82dd6352fe349e4283ac17a3d8f2240536eb007508382ea4824318d94124c5632ec09a15c70f80ae411972a51a07e8ca009b856c6cd50404c4000018027317d3a604f2120064c345f0606e01e2e4401ac32ef620121a4ce1021b079d7c633c1f2228413b8a6644c054058311c03b808175f4e4030a054021440099b092168602006241fc9b373c04840d802c01fb2fd7a61c92e0426f078609938805ee09405548ee04556211bd0d0159025f51e364088c0c40ee41741b9754144e364211c2d8bd47a6096ee5c12a018bb052aa125689c08ac3fa7732be2b1427049d415497a44c23ba924203c4f732e41207aea60056879e9a80f813d0024185d7c9a3051e06ea7d80920ebf4d96c60a48be4046c1a8ede06e15ac824140c32475318600a074c008814fbbf5101fdc26c0b1026972103c025e6a000bd29689d5a602d264401d82abcd987e0d2ed0c0c9c5f2e660360d002d80b34648dfb46e06089e409906ec3c485804e26a0012c000000 ++ decodeFix 25 15 5246204567 0xcf429cdfb00d48b266e1ba855333d014603ebe186a095f5e60dbe0f97d70843168f004450289e8a77858759e06210bd97458a88dca4e07460d99d104a0e9e7a219d61c31c703c07f025006e96a3490ea415e87d00b2aef9cd5270287019008e0dc9f534c03162fe030c33e11b25c0764d4c0900f061383682cc20d813823291a05b83281500562a1be8287a0a433960912000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix077 : List Nat := decodeFix 26 40 5335017308 0x3bc03de2a40088050d9f036105ca4c12c40ce1811e206ba3c007bc17be578a41fb612428c46e57b883c061c1e407b800de932c14f4e0122161a75da20005d3e9249b343945e16c805ecf4407f0314fd93760a2a0d80154242c2e592409a0a82ec8528e9d7a44ae600c56307b04714ae1e0a7080e68a96df10000696a58072c3526e367406505a401a836ccb423c0d4a000049d77f20d14a04224f406ec11cbfe76e0eeca680e0c47fce22782e880d425b8447309000041ee640008328cad37a036c898020c50bc9e79c05dc644072c02cef86a80a42f6012501f18fb44e1e94574205c052c173cc1dac7a8197018adb24ce0948c180b6c5217965800c4625c0fd828e45c20c04580b40018162bfd1fa082aecc05dc55d2a42a610302d8019c02a02d15c0ba26b814b8086451210075eb280588a03c4a1de02f458001e8b4165082a0cf098811e841cdf6484093b0a0037430f3c015017de118004388c3e36780b8257c045027cb2848603fd14c072caeab0c15a49c82f8406c4667af1b219140ac022863ff8a0062b5e9a82540000000 ++ decodeFix 26 40 5608720400 0x26c18d501015e06639b12000a5c12407ec5d694522401c0c6c028018baed4bc04d86e802cc4255747a409068e005d8df51fb8220abea380a3c304df73841fdc02430c4fa9e9c86e6096940b4ac774cb4342021c8b400ec7c91ac1280d4226409503c43020380a126a004f09ca21e89610622dc128495dd7785a0334664039c9aa3611e607fc584000417cd6c1c82936364093884d20f14809144cc09d42bf8a2012149e93c0208029b5070a32fa3081f0835e5185900c5e6c406746a4d514b80e0ce280564d7951d71c036e7a401a810baef7c00cacad800580c266469e02b2da80330a9dcd95c6038e14003e02e2b6112e15fc81001f8181992591ee530dd3ff01b8e203a2162c0501958017f3d60405ce60807e82846a078c01aacc0019c2ca70572e059cb3c01440a3d6d5906001160787e3f8b5d86c0a86aa810cc5b74360660908ca40510e9dd711ec1e5e3d4378847e17f0002488f9039b82a1ab512c235a0983cb40c89d022e164000022483d2c5789823c8c9c1fb82a3dcb35e03509a4065cd13c4603600e47b40100000000 ++ decodeFix 24 25 5864526524 0x19e83d499206234072954ce018a190029f549aedd504a1ad8065c6c0d11884067087808a8de526935857808902cf93da1686c1c7420c24216618996409301181160bd5e142c0038404c05c223c71da8815a31402913186ab72e0c3009016e89ca351eb81ca926002a052e2d704096857c03f861b7ed1a814b867010a4d48222441504714093c97989c350b222f411ee75ae2459222560080b51c1ef682d03f1aea06a3dc656c44c02330880430f66da61b893d15f02dab9188e6fa091e20c0abfb6bb912404b002f066d0a160469222a0f442d08533fc5e402661aa01734eee1a3f623022d82b84d15bb62b021fc1f00a2000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix078 : List Nat := decodeFix 25 40 6018343340 0x328268e9844368c45a990d82f9dc280652139aa4b28188b1900eb27ed8109602d3210020c1a62c882626d83680198aadf1ef7c1e74880267a431a1d8105f229a095b502c44036084e4f0002215dc1437208161100ffa0c750a2dc21885e832816abd10d38369081036d36e8d89de02363fa0306060e796c615150e427dda7894cbf41208dd00c00e3b1a0d40be68fd0b323f18c6395012f81000c07656788081c643082b8824a776648110567819a0f7b06da5068b8a8058a0fd37a3b80545592068e27fbbb17a1312bbc10f10e61c21181128e3008b87e95f6200ae2405071e383e920fb03640b20062a89f4e2c0150636425f16ba3daf14102192015531a0eb17702fa8620377023c371eb02cd72600a400b1b42dc05deb7405400803e2418254dc203d32e023a836887a0b60d8b3b5e5886a0b7f7ee05c0789bd943004ec25c00d8d0d610090078c5e804e16e12a88680d8b840004025ba234103ce186027c20efbf7a20a8ed300edc35b83077838606106339056ae210841bad4047a58eb2b268029d37a01de000000 ++ decodeFix 25 40 6262446020 0x12e1a260cc284cb168b23e82ce05403fd0ed993c1882531f2031385cb52b5100ba012016e51f53a7e6176467c0ec01871a6f9416ec7001e09b6f7ecd415f409821171f195b009314d34e03e4045a6569a07e62f80ab1027c5036416cc7201333cad640ef10d34370dec34520eb7e19971dc285141ca1482601342a00014dcd9c43c008fc09002015544ec2d0e18a6e15fb55ea0c95f0baf7ec11a415c43b7f405c846006d0cabd56bc812a1fc0193ae47a144401df1ee000b0712da2370b712240323c6281f44e216e5143fa93ea8787c81c60e1010c0bf82cc1900ae0c2012308c8de95b167a452148e6a0cbc79804105e4052838bbcc8047434028d468d0d5bcb209da3d1073437c3234040a693fc00f203968d8901bd436c32a846d7cca6c217c8d034f8620b986681c3c0c018a1b7fce30e02b70ba00ae0dbad118a069c99c0aec37d21a49c1b48d8010f8bf241c54021a30a00cb06a9aa308066e046095c0e35957861a005f818807fcbf0b4c16c9be0081180ac8c5601a21b6012452027cb4918103be0dfa000000 ++ decodeFix 26 40 6512814086 0x878043ac54034147c2d61081a5021807d41b71a016206ea1e00d5c160c3e7d61fe006c387c34ccb97801ced1641a98fd08ed3ee250aaa03a681d63eb0f00f780880af097a22949e3a110d822e07366176a20e32904038c19dbe910a10100881fdc09d9e3170127265c164ce0a4ec4aa06b855c05a42c12a644e0556ba405ac2b1f6464e09562580d902b11395900d5ea6419c03c75c323e0a56f5403503f6618000cb96150572c9374a67d694f81e4634c38ccc706c05e05c805c0341a483525edeb20657426b86c7ec1344f5c130039db8d0ac4e98ee854b1553e8975a220ee18336975f30872e2eb425c3914ba102f1f606323c4053000a8483100b26af00f6411b6aa67c0e68d1417840bd81f12c120e6a012e83821a6350135e25802745c920b6f0261c89804f82a83791a40540c080534049c0b1500bf652c02103a24352d404dae34000814d30f22016d6e8c2cc40984e44522f482a03e3815036049e1a1caf40210db506d000104015013b60391f32c062b648cadc46290e82d6297683841ec287db786e28101280c28000000 ++ decodeFix 23 6 6774598115 0xd48fb8006063d0b0bb64e02178a4012f1a666d2a21e200003bbc22df5a020b147a21303e182101b8522384058e5f06341ac57ccdd0096000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix079 : List Nat := decodeFix 24 40 6800150096 0x40a9241c0b25e01bc049021e31e0329120a9b1080ca025807419369680429a28493987dbc1597240a825ac065206700e1b84c43000487322566002079a57003fca3dc4055017920900e00b884e0041c7425c0fe003b040b003e387b00386adcd97ec05083a800ac43fe603401da067027e5fe5bd0002efac50343dd167ca1c0f22c1d03e85df7f24041340bc808fcf877386e81dc23c01858162f12be0e6890c060506a0588502f61fa00b946e2b51c811d0904052182f8b1a403b5079025a1fd19676c12e45f40e3c3bd94825099d22f08c77447aa720015a2140248feeab801adad3e837252dc1115cc02e8ba00239624efd808c5a99307983d784a23e021a45403c9602318cd866c18e0598067a5847c0274dd4049fa4ea1c870ae327b126c80f4a806c09b23e81030055c8db602090e40080e7039c77c14e051008081348c84c0142a0601c715228903612c23d809ae268e7d3705629a908275a8d810362a28f48305096310965849b0e302c90006933bc1c7b0c01209b552905302f90bb0340000000 ++ decodeFix 25 40 7009395605 0x5902fd4f2430dce499bb0c412adab8160954560c352d9b9613995279d7100969af7a894a0b6355c8965ade3d4b5347bcbf4bc825a18e01942a0c19935084010c02ff34878027308ed17c02fe7747836c64e623e855b8fb62f254445f57a83be9177aa02f80e82e7003258fdc40fb0f3d16e0ae06142f2010057425c011476c9f2000285102034f0b5e00024848f1e105eb1772cbbfb06574720a708e38d800448ca0b06e689384ba4cccdba03081d973ca01c002d589705110c792d84968f8590587401108211804febf801804f862ac9c0dd84280c9a59552800080082303342d04b30080a0650a122610f6831b412250481ac08acf726d010f14581b488734d4db81f3be2024531fc3083211141b20c3c224295072111f11406001369da78880d87807be0f07ab87a836f02e035e344d57078004618a002612a88d67a1711134032929901e9cc390dc2021b10194fdc8871e9fe060d0ce38ca3709e90f007ecc75a9800206d2cb4080c859638fc43c70de0013521c6654a00d3a27012515930a88103e4092049c000000 ++ decodeFix 25 40 7239813089 0x1080860b4c00080a908699c2285e9041a051d831bd8bc703216310ac7343b42c01010565c2912d00560d76f9c09f82401da7c420fd640046970646d37056219f09319504120e5020b0d6038211c5d462a0d890ec0044545688ae80c85de00008571d40c00c30b77009e016f0fc1201d702601b01faa36324139ecb02676c3e8eaa101f2494808b3927ec5c28624404095a0ddcfb8231809002167819e25b67e33c430c0abc2497986e80bb40201603b2914caf81f744b02f40fc0180fa0ad14c212481928167d61626fbc16188a1cec44c2c05cd82920d91a4800052e0e6065c3915c483602a801a011443d0cd07a0c562a008ac6ff19e6e8a71c0000ad049b9a97b82a6a3b021f09724682902e67ee0458716b7460205d81b005a4ab6d1ab900fe16a009d097cf208e032d32303384ae366b4c08b4152082229c13050c538802007ec3d00e6d002e6032843392b3155b1846200801db6ea9c794a07681f4066b29544e864008463400c92c39d202423a4de044b02991c0bb03ee32b07731e7b572f22a410085096000000 ++ decodeFix 25 25 7452928766 0x25602234f001f8f31e2112e076eb6003a8a5e74e1d810f115017b0226ec08f0dfe0fa0c363e621a26505131840732ccd2ed06e3314000195ce25e347081708258048127557205013110d020d9500e823407ad0300afe6a863960e18ac02006d9018adce2c12b91c8195ac5b84d278145311022511fb038088396878e7387e3c5401002722dc00e47c16eeeec3634a20538108c61861138416703aa6c3d909420dae1be0ea2d9bea02b4150809023458a07be52c19dcbc01bb8e6d631e8834382b06070a41d3ac8025303600f2b68dee2c00ff6c10121040d3faf7009c96a810f91ac03cb982658f0017ebc14819801b6a0361390000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix080 : List Nat := decodeFix 25 40 7684369604 0x16e0228e980384ab3d74d6045a48f08548269b8dd105978790310c6e97f2df07776e80e8a04549241002200d8014052956cbec275c8b02d414fa330210ab38970398399ea78db376c7a25fd889fa937d83efe39c2a8286fe1903461f5c20361007efcd1914909a824213c5fd4b2f0b0d7ee103ea8cfe103612530a802588590c200c4aaa08092aaecae14d4060f00003eb0cad268361062234135f427ff454248c0000318031a56ecdc37840200e0981ecc05b0300a3800be0906f3182045320604a61bcf454141caee9420d419bf2a6980e784100c08eac4f8f601ccbde02c648a8421bf059c15e0ac6c183036b0132070c15bcb8b180898847404090e8ce529090034903d00a007c7e388a22be49a3d7c3662011c806e4bd804b603e6507dc0f7c4281e902bd16dc208ed90805d11dcb1724a065c108022c1a9ff7832037e8e0008120fa6e1704cf9c2819a2afc1153a0b4ec1d15e0367b10a30032c5bc02260b8b7e6cc0f5ce2401d16507f21800cf5c480c945362644c0483112065316dd8bbd115b0000179e000000 ++ decodeFix 25 40 7964518130 0x47a03a83d8062c5f518201411004981dfdbe99921b8847beb0bad1b61d5af2120b0941f027ac72d63a0fa46ec1ac08dd59c010162964002b905e568af8cc80b80ba207a2d2aa8012905001063075427ec1d7c51023c4d7c0cae1013b4af80ff81baeb6048e8b355014310a18584f012d3e600247a018a06c1190e10192870f93e60c86584800b18dc82ad7901010230070183ff914d05075900574e5a1517ee07a808c062c657fe4c0c15597a00f19afff28b00818c54073e4002bd1df0f861b20b0cae79e91ec320a01404e132b5870683acc28819185389a40d814521a02773ed93904a00703ec005e4d688c3b6091a7380d827ad14e4d0120485011a057eb983883830cd04d30aabfc871063a84e0ace52e1ef29e0acc6380a98f493b6ca02700e0037f9223b80750210264019201fd1a899058c80802ec19b3f986e06f4518029cc07f8c12c18c1bb01a101f52119e8779085063200147c26205ed15205a4e5b6db6ce615c3649dec607deecd814685301daac2c65016821d036010751d338162624706c9b70000000 ++ decodeFix 25 40 8208669101 0x48e11486300b902fe9329041f3c8e801789f1efd8a0668bf702ce09d29f35d0239302043831fff256417f6f102204ee88a666015685d010d4c888c92080790b4006041b81f98e055e02e03c240591b6a2168ad4407948078f4024d0f5e88187c061785248bdcb64158cf77d782ca08d94dc038c5de54117c1c741301316b2ca26ae4408ca901ee0a569855802053ed036a424a191aa082f80a09ba3d87aa000578e14c50e0761ab43b4157c04024913f21807c111036406ad6831182090bc059202a46546ed8480f324680be4bf29b63082c011b832914232e60207e332a001c1d1181b3e07307000b4106df617ec27060880698d7619c00419911401320d1b3e17900c20f0016e25a6d784e11553261fee5222070360bf901015b0753a9258013200480ca92c1b3d048464a6f00960edfc79de0db259016fe52bed986e00d21c8000c4bd30236408a20200b299bf30c16845320300b305adff8380fcf4e80b841d9e7a38405f44b00368cc38fa0040bec78806891d6ca9c0933323d004632ecfb1a804ae32401dc000000 ++ decodeFix 25 26 8489192918 0x33088302b0b066666a53660f3e70800c322dde6596162689802e47734485801b246602a4c75f84a200ae5ad805310e0f77c1e09c824a121460c59a68416fa2b81bbc08fd670d40e6c5c01aa1b5997ce5027289200985ab9b83f00645640038e1bbe803ec308ebc81194b7a554cec0c49e880bf9c5e49d8e84b8bb100840e49333e1043316600cd94792417e284630c2ea4a7cc045602a10c003fd8470e99f48224b6e02230e33a03d10d368aa166661e7d41e00e664c8153048bb570702089e9808f8147954ef0aa6202096c1848eb8e21c9d79428c43c0ca8236017b04800486ca84ee800d508b806893a307d53048ab8a08ca11859c0da02174ec0094000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix081 : List Nat := decodeFix 25 40 8663669402 0x59413ce1bc0b96742a088b00d29b40012b415ba8e106f83830d5067c5fc209116f7a61e8451e3df5680fb69e417c4f4993ef4471a0248425116e19563072080108740df6bf10907cc1e00c985a6b1c17a0586d000a267842bede43d884281d00a4f0290f049b8cd07d50c790f9a90a2359a06ad10c91f0040a80e180301b0c47af4868cd790ad35f63071ce060e10802f60f345d9de0be267a07de0092c474e137a8f8127cc811da77c53b12086199332829790585b6402412452ab8a928276a227101da82804412742f40a1e0d21910dccae9640db28227c060e896d92112d404553740d06736c009c63aea3518c266a0100cd43d5618c601695798093d8dac905b886b8a90f0a44597288513812181b962a973e48a08190100c8c81c19f0dc55419f01610296f4e0906ad83202341ed0d2a7a032f83a055a3b85391fc28183080e3004170d15c9b8607001737403d1f58ad8878046123a1c81ad03ab47e02bc7cd8c22181012e240d4c81e09477c3bec6100a8926db904da94a09e076104e0678f614986b205ce000000 ++ decodeFix 26 40 8950628594 0x604282024c3dc097d01f7d60556b4006c41f47cf0122650604035c5b30a45d81270004181c6e09013be1568fb8072c275bbf7a6087406c08e81c699e79a119ec5415f5a7747606c28aa6602adc4da92d2121afcd9816d3f8d7955202ee101016803d22d33de02c2b8404901602f67da2a663140564aac2355180d54ebc112021722d6480f7660402046bcb6545818a09d01174d761b744e061c7e407c49c3f6f6b62bb00083fa0199ee108edc62ad9286c3d00205a60c9cc88012d1b99ad1d80e3efdc1200e5f45e2683db4b203f6042c3ff86d9386b258ce44683f62c614363e82538937b9f7f221709183ea0d06b180148c2a58027a82b027e16408fee20093413a4845cc0dfa1781074d4b4fd1500b2cdbc0ca4fe123432405f27780bb01924cb4ce51be9a05a3400763516e25d842c484c973f95010329425c39280341a006c4cd09f07cd42745423241d9ed382c3c9a20966d203d510c06e094592414e11ca3e80b9c6c8df34c22eb90742fcc12b6e543208f06ec0414e475634980bd2de403cc160d0d1e00df43ec15e8000000 ++ decodeFix 26 40 9307700762 0x5972d5e0216542e3f8243c012becf424b486d2cd5e80d722b006e41edb9c1240fb8b301d5843b4174ce089a0040d7c0359c744c30821382504d4a3248708d76f44b944cabb974a20b94fd80f1c873ffc8b408b02380c6848b60a020217ee8404881bd8c31b204a246804100d218f01c1690f501d217241781e618ea008315c12d0561f60380ec002fcd86f065e404ced4802e0b4e64c4ce2aea6ac15a8c1f3bf3ee33527841c70165dc23b415761cc21103871b97be59440c83c08017cf14a04dcd0808b3062065883c6b98f4c614d3b7ce30021040f280b7c1e6dfe29c10307dc149c44f2fb1b204d26cc007000b21783c1d7e99c303422acc40f0059f0dc01888b650671e0d0a92815de119da03780e6ed241ca03b644282416c02ac1ebc0fd73d05614c630814585bdf9133407540a00a20d9b87c7a4220a04407e88529c900212290e80b845386e979204648dc064867bf4b7d62056e4416d02ad1e50d439e4bd04afc302c314a20bc6b1407d807e1b33080eba6480740c8e32383a23a202039841a418f84c372e2a83194000000 ++ decodeFix 26 15 9640626287 0x1025c86f024c41dc23e628046ce7c03b09477f35fa062412406083881eb21206a82f40750d3f06e0182d26950444c4fb1d4840108647c1fda94231f2101140e14074827913e4165bce0aca268cab4c5186243604036c4086acf70c33150e016d4260c791e044f63c82bec3543513bc1f3a6a400bc19643a1ae0af031c0de0463bf90a40bc2dac116c126c5a1840ead04c0dd8000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix082 : List Nat := []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def fix083 : List Nat := decodeFix 23 40 9774064583 0xf0078463c0cf6b6fad02c066540e00743dd004ef056a02d08a16f2322d84154888819681574d4e008580780a18396572ca0b2e1e810a263e8ec538363beb01f551a2d23b808504d80b5ad66c344403aa84c04d4a11db2d202f2618051a09a08c6902c2205052e1592e91240bb9b5801885064f10401b084801691e834c00156449e1096185e8c5305243d300950012eacc820c5000355a4fcff502017082400e9bc35bc4c198934600cc82e5659982cd06a00180130088f408548a004b93f2e16140a9c0880c6ca44d680112ad59202a4b6b705a300cca840063447a2c3542504e804858384363ae057200803e43c06181a062042c0afe4a48d1cd017ebf601801c8a6292cbd304e8299b28d316e4098a9280e14155851ab0b6d4e2033e4465c9a1055ba2106972a35a0ffc23e0ec03a527afa77b6054cf740071f8541a1b065012a032038d6250805ac8c700732e79ee08c15bd8900f795ee68190150406c0a084441c88d0146446020c6375788c80fd8b0012e71dd8c3402324670181800000 ++ decodeFix 23 40 9840297785 0x1d0053c7c005ac1db9e0a2012e1b201f672d83d7a81350a600b70bce5633c1a64d48259b2584231e198293c2bd001276880024f1a6029e1bea54008d6e00818562684d0cf408241c003e0704b217c193608013397972ec25042244800641ce5f40482831e0022c2d034edfc140a0b00ee9640011200acc1a80b307498e0e401f62d20378c2b915068182c4a00ba0efc8e1a82db18a8589885b216b4304a12415607af641df713a18443744631419b001421400250298206940ae136007c07517d61a3d6204070900126332703796c406462de7b60100bd40300150e4d0e0cc6f198a099605abdf592142027c24405f15881f01ac12002a625db812c0349c0104b39667aacf479281800fa81cd76058047e25401cb16f1d20707771e006d02ac5dc530274822026306a69ec2436fc3f00b90dd9cd400039829c0564f1111bf406204ca02a407c770ea837144d045d3968647dc1a1d87828aa80d3d00407630300aacd4f794415c060064a18830c28d203f581e015e5439c00a00779318095800000 ++ decodeFix 23 40 9895554818 0x39007e6200003109d8e2200d1c42a05921c7d845489544370bc852a5d4ff8293c888468027e52058134e35411681689c35f06583ec0a31039584d0011f0c700f409362a3bc14bc14014e8f686761006e233c059018a1421f1b841562d089bf97d9280ebb850015747426c4438d8eb00d60975d54500caec501328b36a4875113b68e10227a1d5188850d87400e117c0588c40e105b81b700aa7606e50f8f506e0c38abe9dc0de543a13f03158298f80d1237012db81616368186c1d00f205e69b37c19ce670079467dca16105a84ba0790a06e18ed85ef87b0bb2aa6f402980ec9ef80d685b2877280af64801150f9e6bb2e0a471860474253ed999069910502dd6a4ba428c1194c9807388ec7417c06aed4007d43650b8bc012365200c67f8c54e182ac02200180c1ba880c23a1af008c005c0a88c0b9a3b8118808b9e0d40bff81a0e5a3d9ba85000b436400f55417764202be5f184f32f291d37005106ec09dce5df282c04ab4ce087c1df17800811622001d94d8ab313145dc7e02c3800000 ++ decodeFix 24 21 9959336243 0x10e05aeb7a056214e7791520dd83581718c82de9a5814081e018b0779c1092257e84019000fe85c74846a3f504cb5998cb19e081034c09dc0654cd808391b1406ec0412383e80199110007031abd59c809d09f002a02255a3fe04a0bfc04f481ccb482833e0c700490f1c506800b12704100c3c01d46881e2ac801c51673af4ce097241410cc122f948206d511006f714c6cd4cc107c75418ae004c6207810f24800d4050abd5e4045e68004883780921b815fb0b028d0c613e61200b0078009c5dca5dc280930a600e6000000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def primes : List (Nat × Nat) := [(3,0),(7,0),(11,0),(13,0),(17,14),(19,1),(23,16),(29,20),(31,23),(37,31),(41,37),(47,28),(59,49),(61,48),(67,39),(71,44),(73,22),(79,1),(83,72),(89,58),(97,24),(101,86),(103,58),(107,46),(109,20),(113,40),(127,79)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def row071 := decodeRows primes 0x23104120080fc929023110548841286c041a0b140eca39dbc1983cbdc53712f46831cda888ad9c60b1684ffc951274349e0538240810c4c5eb21002e02011241f4438890904a012523100c901e58b55aa480720c6c8e9358940149d64b89f67876205496b2a04ee1e6d81ce800c4dcaba8c626934b4d8985a04f3aa8c37eca00a6e9c5ec37a196808b2394a8048a8bbf4c329159c2813a058118808c1068f52779f0601b512aa4c000000000004158839b6cdd978847a6243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals071 : List Nat := [2689834145,2693903495,2695209995,2701416338,2701433975,2702520599,2706618815,2707978184,2716067261,2719481243,2734864856,2737952423,2741887979,2749767260,2756850245,2770657601,2777157983,2782387541,2808190940,2811080414,2824754474,2830480670,2837210855,2838727748,2855192702,2859428129,2864717543,2872803299,2873732417,2874402086,2884172882,2884185992,2887639610,2888828960,2905497086]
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
private def row072 := decodeRows primes 0x239c69680e8fc96982391054e851abee851a03142eca39db81983c3d453592f46831cda888a59c60012a47ec9512ec34860138240850c4e5eba5112e038d1a71f45b9a909a4f01252318dc901e59f55aad9a720cfc8e9758940149d64b89f668762054d6b2004e41a6ca1ce800c4dcafa8c6a6934bcd8985a04f3aa8c37e8a00a6e8c58c172397808b239488b18acbbe0000000000000000000000000000000179f0601b512aa4e5726c5610fbc15a839b6cc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals072 : List Nat := [2911514378,2913543785,2921973911,2922747515,2929246589,2936273195,2937312878,2946526082,2950253381,2952539453,2959209692,2963996843,2964648290,2968214279,2971293608,2976013532,2976593639,2978697494,2980481591,2983724441,2984484410,2989171832,2996609570,2997172019,2997931172,3003605435,3004543559,3005127254,3005637374,3006917273,3011054594,3015420956,3016347596,3016391486,3037570028,3045287429,3048151193,3052127615,3064228841,3068624711,3069221081,3072835859,3079373615,3090585515,3100926740,3103231283,3106263452,3108858125,3110568158,3125033669,3125258705,3126054410,3132634283,3135216023,3135803501,3135934280,3141979109,3146250935,3149237870,3165193271,3169242893,3172596047,3182489579,3183682631,3207403169,3209307293,3210188369,3214222490,3216536249,3227056187,3235764359,3238997732,3248580872,3250807709,3251456519,3255270560,3260708531,3264389945,3265195013,3268359026,3271063430,3274086566,3274471121,3280137248]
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
private def row073 := decodeRows primes 0x239c69680e8fc96982399054e851abee851a0b142eca395b819835bd453712f46831cda888ad9c60117a4ffcd512fc349e05baa60858c4e5eba5102e038d1271fc5b9a909a4e01276318cc901e59f55aad9a730cfc8e174c940109d64b89f678772054d6b2a04ee1e6da1cea02c4dcbfa8c6a69343c58905a00d38a8c37e8a0026e8c58c132397808b239498b18acbbe0000000000000000000000000000000179f06119412aa4e5526c56107bc15a839becc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals073 : List Nat := [3294355172,3298343219,3305013344,3305459309,3309919940,3310077032,3310096298,3315835022,3321522983,3323983721,3336738221,3337368473,3342000503,3346778132,3357655502,3362087402,3363585431,3374184998,3376804931,3385486673,3386469452,3389976875,3402607136,3410487869,3412336100,3421328375,3431711267,3437433323,3438144251,3438157733,3439191992,3441517649,3443324726,3447399797,3453209744,3463555478,3481973582,3489509462,3490919756,3491674016,3496283306,3500253389,3503866658,3505148666,3512898230,3513548582,3519544619,3523343966,3524514758,3526333106,3527989250,3533351831,3535379678,3537969473,3542723693,3548337623,3560794379,3563360369,3565548542,3571967255,3585479081,3589910915,3620512310,3628158341,3643464368,3651165143,3656017517,3656646194,3666285269,3677147645,3697305629,3701960195]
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
private def row074 := decodeRows primes 0x239e48680e83a96982299054e850abee851a0b142eca39dbc19835bdc53792f46831cda888ad9c60017a4fecd512fc349e01baa60858cce5efa5112e038d1270dc19ba909a4f01276318dc101e58f558a51a7204fc8e975c940148d74b89b668772054d6b2a04ee1e6da1cea00c4dcbfa8c6a2814bc48905a00d3aa8c37eca00a6e8c5cc37a397808b2394b8b18acbbe0000000000000000000000000000000169f0611b512ea4e5726c56107bc118839b6cc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals074 : List Nat := [3707616482,3723387722,3737243795,3745278437,3745933343,3755218322,3760208198,3760802636,3771191870,3780901343,3783164681,3791246744,3796936355,3803660759,3809669603,3825655349,3828548897,3829490780,3829793294,3839366078,3841286045,3865597433,3868327787,3881621039,3883945004,3891262667,3893408417,3896154545,3897426704,3906823982,3912865127,3920266205,3920279036,3921780074,3922126955,3923793191,3939663968,3950130599,3953609861,3959503565,3961623977,3967406504,3989247173,4001479949,4008366554,4010505329,4012807991,4015535123,4016188622,4017219260,4018087082,4022650277,4028281469,4028502047,4029311687,4032217667,4036777370,4037320556,4037612318,4043132651,4046869727,4049446910,4054852370,4057544318,4062503195,4070508920,4078479953,4079276525,4084088066,4087306625,4092686414,4097104910,4131289535,4165855328,4166332910,4168658867,4173355730,4176413867]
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
private def row075 := decodeRows primes 0x23be69680e81e96982318054e8d1abee851a0b142eca39db819835bd853792f46831c5a888ad9c60317a4fecd510dc348e01aaa60848c8e5efb5112e038d1a70fc1bb8909a6f01276318dc801e59f55aaf9a7304fc8e975c940149d74b89f668632054c692a04660e4da1ce200c4dc3fa8c6a2814bcd8905a04d3aa8c37eca0026e9c58c17a397808b239498b18acbbe0000000000000000000000000000000169f06119512ea4e5726c56107bc15a839b6cc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals075 : List Nat := [4183968938,4184742581,4192433264,4193670953,4204163654,4209777413,4210918997,4212108665,4215265700,4215528635,4218664889,4226317595,4240855790,4242031601,4260374291,4269314549,4275084137,4277142614,4277562371,4281812456,4299774881,4300012043,4305562271,4307628782,4322974148,4334699570,4338909074,4347638111,4352737034,4354681109,4358881928,4359891629,4363157171,4374347525,4378106549,4379315531,4380366392,4385364245,4415749544,4418085611,4419179858,4431389363,4431669317,4436543165,4443842324,4449798755,4456923938,4461636800,4466517137,4466918972,4478756123,4479294605,4499618177,4507045562,4512334760,4521446687,4532518919,4546484666,4562514833,4563258353,4571047847,4572770498,4573837361,4574373218,4575059345,4579308380,4582839830,4591470509,4593827549,4594229285,4601623799,4613571440,4648956623,4651900874,4654176830,4672408361,4677113978,4681060526,4686921146,4690242104,4693917539,4700607719,4701278081,4706008394,4709890832,4710397568,4713536033]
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
private def row076 := decodeRows primes 0x23be69680e87e96982398054e8d1abee85180b142eca3bdbc19835a5c53792f06831c5a888ad9c60b17a4fecd512fc348e05baa60858cce5efb5112e038d1a71fc5bb8909a6f01276318dc801e59f55aaf9a7304fc0e975c940149d34389f678732054c692a04e21c4da1cea00c4dc3fa8c7a2934bcd8905a04d3aa8c37eca0024e9c58c37a387808b239098b58ecbbe0000000000000000000000000000000169f0611b512ea4e17268561079c15a839b2cc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals076 : List Nat := [4723317296,4726758242,4731225560,4736514239,4743752639,4757331266,4778796566,4783303079,4813845503,4822118810,4822452806,4823825597,4831035527,4835206133,4841529710,4841835917,4843036613,4848009857,4850220062,4860089012,4864979138,4876891106,4884418850,4886701298,4889776799,4891139426,4891226987,4901764346,4910351738,4923659288,4924286750,4928021789,4932199484,4937550914,4938773894,4949733161,4955509106,4962141788,4970795741,4972854455,4977201953,4984461029,4991050976,4997288774,5000089631,5019580604,5022109661,5023484828,5026779887,5028520397,5043984038,5068927190,5076916862,5082123692,5083518758,5087690393,5089311134,5092296050,5093820203,5096307785,5105671310,5113560359,5115637796,5117721047,5121917810,5122448081,5133352733,5141337827,5144675909,5148108107,5150676680,5156363669,5157516479,5163165611,5171784341,5196572708,5199576665,5200557119,5201751707,5243756444,5246204567,5267404700,5276621828,5284498592,5287898555,5289705893,5302020314,5313889058,5315736809,5317519499,5320625756,5321956769,5322978680,5323492667,5326415603]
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
private def row077 := decodeRows primes 0x63be68680e8fe96982398054e8d1abee851a0b142eca3bdbc1983db5c53792f46831cda888ad9c60b17a4fecd512fc349e05baa60858cce5efb5112e038d0a71dc4bba909a6f01226318dc801a59b55aaf9a5308fc068758140148c34389b678732054d692a04e61e6da1cea02c4dc3fa8c7a6934bcc8905a04d3aa8c37eca00a468c56c37a387808b2394b8b58ecbbe0000000000000000000000000000000169f06119512ea4e17264561073c15a839b6cc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals077 : List Nat := [5335017308,5341570790,5346184853,5357631905,5360239817,5419534508,5422742636,5427055202,5438857394,5449358588,5449908557,5450080634,5455705118,5457158171,5459838071,5465218061,5466835391,5467174358,5469212369,5469396425,5474687591,5478000404,5482486301,5487204095,5488370429,5513008394,5516599742,5520083105,5531186834,5539248899,5544659360,5547029966,5550261671,5554015112,5581760810,5581817789,5589049205,5590605260,5591449421,5591780588,5608720400,5622432854,5625201185,5629210232,5630031944,5632791293,5637502076,5652828653,5658822179,5696541056,5697212141,5700138482,5702778002,5702876111,5704681967,5706261377,5709287138,5720419259,5721215519,5722311950,5736440363,5743406972,5746939028,5747109860,5749991558,5758696085,5760256001,5770390370,5780211929,5790477047,5794426361,5802590117,5810408537,5826833141,5829998828,5844634343,5848981595,5850602312,5856724109,5863423550,5864526524,5867956649,5873129411,5874493364,5875154360,5890731164,5902861610,5906899091,5921342975,5928714713,5936427005,5938910756,5943975494,5945576513,5945916014,5948482370,5951728109,5960702900,5973113288,5978980334,5988669956,5992312478,5999393711,6013362794,6017586431]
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
private def row078 := decodeRows primes 0x63be69680e8ee94982399054a8d1abee851a0b142e8a3bdbc1983dbdc53792f46831cda8880d9460b17a47bcd512fc201e05b2a60858ccc5afb5112603890a71dc4bba908a6f01226318dc901a59a45aae98530cfc8e9758140148d74b89b678732054d692a04ee1e6da1ce202c4dc3fa8c3a6934bcc8805a04f3aa0c17eca00a6e8c5ec37a397808b2394b8b58ecbbe0000000000000000000000000000000179f06119512ea4e5726c56107bc158839b6cc800000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals078 : List Nat := [6018343340,6029998082,6034281146,6036041426,6038199953,6038509013,6044506751,6051349895,6059254112,6067035665,6079096571,6079359212,6079404704,6079697678,6092707514,6104623271,6115674101,6123046169,6125120150,6133980023,6136600370,6138674726,6142732865,6143933948,6151689332,6159959552,6163690088,6177568526,6177965447,6185162552,6191105660,6208291073,6209723669,6220232093,6229720100,6235319219,6237048443,6242281853,6250991654,6257425778,6262446020,6273195197,6279497696,6283685336,6284616557,6285489857,6288621512,6290450645,6291350438,6294954818,6296561192,6298882574,6299117723,6306426593,6309848144,6311707190,6318657266,6319808687,6322946402,6333388190,6363151805,6364078961,6376210934,6382854305,6384280796,6395541749,6401133104,6408369938,6429458726,6436316483,6452222675,6460692731,6460978016,6465054230,6472246289,6473047268,6478418462,6495955139,6499847954,6505661291,6512814086,6515467709,6521927333,6555715736,6570088709,6571465829,6572089673,6573454424,6577264781,6577566872,6580353041,6586419740,6590098370,6590874593,6592035467,6592078547,6604272386,6628779530,6651143315,6654935072,6657472652,6660887252,6664609691,6674273345,6678428249,6682390556,6685213013,6688039097,6690927455,6705649739,6706295342,6707990039,6715552814,6725490263,6727416386,6743999279,6747459560,6748904486,6750703046,6772183196,6774598115,6777711869,6785600897,6785886572,6787616729,6787978676]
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
private def row079 := decodeRows primes 0x63be69680e0ee96982399054e8d1abee850a0b142e4a3359c09839bdc53692f468308da8880d9060b15a4fac5512fc201e05b2a60858ccc1a7b5112e03891a71dc5bba909a6f01276318dc901e59b55aaf9a330cfc8e975c140148d74389f678772044d692a04ee1e6da0cea02c4dcbda8c7a6914bcd8905a04f3aa8c37eca00a6e9c5ec37a387808b2394b8b586cbbe0000000000000000000000000000000179f0611b512ea4e5726456107bc15a831b6cc800000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals079 : List Nat := [6800150096,6807315188,6807316871,6809777609,6815712074,6824732393,6826117490,6826433444,6841573184,6841661027,6850112267,6865397138,6865821674,6871591088,6875619578,6881424569,6884423114,6888599672,6896220194,6897200756,6899286026,6905626166,6910271723,6914574593,6923054066,6927124928,6933283250,6940908452,6947193185,6948307193,6955310546,6955370978,6956126768,6958811456,6962097830,6970591913,6984993794,6991603292,6992785655,7000651751,7009395605,7012223402,7033748291,7038125663,7051190519,7052879888,7057100111,7066850654,7068073451,7074928793,7078868807,7079504948,7081750217,7088301866,7090517087,7095065624,7096177307,7102077953,7111930187,7114536032,7114605794,7116240701,7122332093,7127165978,7136486642,7139560073,7142539913,7146432386,7152806516,7164470780,7169049764,7177287197,7185104288,7191989408,7203011846,7207068416,7219009628,7224202046,7229778113,7237268894,7239813089,7243808399,7244489471,7254327272,7273813046,7288317893,7293219866,7295218829,7297955261,7307771018,7310258258,7315875551,7323308627,7324546784,7325754698,7329422873,7333867238,7341349487,7344906497,7349432183,7351080845,7353145277,7368653840,7369852892,7371549239,7373366318,7388349407,7411546196,7413621386,7413809321,7415236601,7418000189,7419164945,7438696757,7444732496,7445912381,7448604173,7450016885,7451357825,7451704004,7452928766,7477580801,7482213392,7484337677,7496301563,7497645986,7501428014,7514339597,7528609709,7542797006,7547135060,7551201227,7559474207,7561830950,7573459001,7581898151,7588879328,7608409520,7613248268,7620665894,7634089235,7642265927,7642830071,7648266398,7664199359]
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
private def row080 := decodeRows primes 0x63be69680e0fe94982399054e8d1abee850a0b042c4a33d9c09839bd453792f468314da888ad9860b17a4fbcd512fc341e05baa60858cce5afb5112e038d1a71dc5bba909a6f01276318dc901e59f55aaf9a530cfc06975c140148d34b89f658172054d6b2a04e61e69a1cea02c4dcbfa8c7a6914bcd8985a04f3aa8c37eca00a6e945ec37a387808b2314b8b58ecbbe0000000000000000000000000000000159f06103512e24a1726456107bc15a839b6cc800000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals080 : List Nat := [7684369604,7687366619,7705510004,7717209197,7717965803,7725106700,7736374865,7745844104,7747588991,7751494061,7752211976,7769116976,7772681009,7773700856,7777081244,7783133276,7795815263,7805338595,7809185057,7810028726,7811851259,7813034465,7819357457,7820984264,7842119612,7843781129,7856047502,7860424175,7871487440,7879400825,7879530860,7900731512,7909774091,7917326426,7922825510,7925531612,7925815406,7951887212,7952519759,7958130953,7964518130,7975243106,7986822902,7989984749,8005039304,8005049792,8005562948,8011870730,8013555203,8013815864,8018571032,8026585331,8032017122,8033415899,8034856385,8055658088,8060731124,8068968806,8070337487,8080387730,8091822203,8100212213,8107290047,8110615985,8125665026,8128843508,8132456351,8136158270,8144154056,8146333907,8146787456,8153857253,8157032999,8158033868,8162324774,8166972404,8175018785,8178607820,8202702128,8205825521,8208669101,8215344035,8220020429,8226712394,8228653508,8229397955,8236147334,8238631943,8244054752,8246004335,8250921278,8254762631,8260145294,8265080381,8268516149,8275573763,8292801380,8296611431,8301890336,8308154363,8314791656,8328448280,8333676920,8337546962,8341579388,8350268078,8352978191,8375613986,8381767523,8414206547,8431083572,8435293358,8439510473,8448124424,8468187194,8476003469,8479280255,8480567741,8483174780,8484744725,8489192918,8491489550,8496637229,8500197716,8504133116,8507316179,8507651624,8510034899,8516451239,8518312679,8519476877,8524975247,8551482803,8553355289,8560791872,8566809578,8568627818,8580519386,8587689017,8587983596,8594325638,8596168565,8614878599,8618784683,8637846929,8651268827]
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
private def row081 := decodeRows primes 0x63be49680e0de96982389050e8d12be6850a0b142e4a33dbc0983dbdc53792f46831cda888ad9860b17a4fbcd512fc241e05b2a60858cc65a7b5112e038d0a71dc599a909a6f01266318dc901a59755aaf9a710cfc869458140148d74b89f678772054d6b2a04e61e6da1cea02c4dcbfa8c7a6d34bcd8985a04f3aa8c37eca00a669c5ec37a397808b2394b8b58ecbbe0000000000000000000000000000000179f0610b512ea4a5726c561073c15a839becc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals081 : List Nat := [8663669402,8664308585,8669139533,8673395351,8681577305,8686247657,8700731357,8700865379,8704766108,8708805185,8709484052,8713735907,8716527137,8725485830,8748778538,8750788406,8754649451,8755217369,8755782362,8772989858,8774933450,8779694369,8784726827,8791282712,8791320284,8793313175,8818318259,8832499184,8850376463,8852011310,8854713656,8875431575,8881357235,8883187505,8887756694,8895771701,8901138452,8914740236,8928393974,8948977658,8950628594,8952073727,8967045986,8968272455,8975386682,8985108830,8995209716,8997783350,8997996758,9007908971,9007939232,9009587051,9026237855,9040177820,9041465120,9044283806,9057942710,9067608149,9072229451,9076605002,9091675304,9110261333,9114259061,9115938134,9126177989,9140293244,9147357665,9149549582,9160740419,9162182969,9166189580,9232829345,9237918926,9265670468,9267532514,9270111905,9277323170,9283299398,9285349397,9295298612,9307700762,9309421481,9322586828,9323103359,9326260400,9329066645,9335865824,9341339849,9350066834,9364335374,9370356383,9371394524,9375286814,9409995710,9419131076,9421403528,9421449119,9425967770,9427962008,9448637819,9455061971,9455159492,9458858621,9460324415,9473035262,9484890698,9499074896,9500307878,9524572958,9525433517,9527258480,9532023674,9540887414,9554173709,9568109105,9568328696,9572765711,9574788011,9583623800,9632118428,9640626287,9641833673,9646436546,9648100604,9651591245,9654084806,9654636437,9667920986,9670514072,9713776823,9718999691,9732889337,9736592612,9746322647,9748272917]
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
private def row082 := decodeRows primes 0x63be49680e0de96982389050e8d12be6850a0b142e4a33dbc0983dbdc53792f46831cda888ad9860b17a4fbcd512fc241e05b2a60858cc65a7b5112e038d0a71dc599a909a6f01266318dc901a59755aaf9a710cfc869458140148d74b89f678772054d6b2a04e61e6da1cea02c4dcbfa8c7a6d34bcd8985a04f3aa8c37eca00a669c5ec37a397808b2394b8b58ecbbe0000000000000000000000000000000179f0610b512ea4a5726c561073c15a839becc000000000243a8f6dd0c6176507acf50c99d05c35625e9b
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
private def row083 := decodeRows primes 0x63b649680e8de82980308050e8912be6850a0b142eca33dbc1983dbdc53792f46831cda888ad9c60b17a4fbcd512fc341e05baa60858cce5afb5112e038d0a71fc59ba909a6f01276318dc901e59755aaf9a730cfc8e975c942149d74b89f678772054d6b2a04ee1e6fa1cea02c4dcbfa8c7a6d34bcd8985a04f3aa8c37eca10a6e9c5ec37a397808b2394b8b58ecbbe000000000000000000000000000000000000000000000000000000000000000000800000000000243a8f6dd0c6176507acf50c99d05c35625e9b
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def vals083 : List Nat := [9774064583,9777795725,9779425259,9779984420,9781421708,9782944643,9783875852,9788007311,9790608182,9791991302,9793111928,9793286786,9796599731,9797534948,9798752024,9799243739,9799474193,9801718055,9804711656,9806057621,9807364982,9807403898,9809548499,9813187466,9815611529,9815613950,9816013217,9818360330,9818689625,9819396557,9819554288,9820874150,9823849577,9826524626,9828161549,9828631739,9828719624,9832361369,9833374106,9839067380,9840297785,9843057689,9845204771,9846949397,9849574226,9851455364,9851582816,9853557635,9854465360,9854683295,9855384086,9861863504,9861981638,9866910107,9867530363,9868309292,9868680971,9869149586,9869901695,9869911109,9870390722,9870475730,9871625762,9872633066,9873180683,9873671762,9876862103,9877817267,9879275444,9880750427,9881223896,9884315957,9884775911,9886038095,9886495460,9886504913,9889804307,9890191166,9892072781,9892316297,9895554818,9898095707,9898586297,9900469406,9903560123,9906315638,9907325024,9907396508,9907420070,9907816826,9909906575,9910351526,9910936346,9914419436,9915029666,9917076857,9917450240,9923035040,9925663526,9926514362,9926901077,9932933216,9933741674,9934205927,9934249565,9935027849,9937028573,9938498342,9939118331,9942934286,9945489773,9945691541,9946701308,9947003153,9951256178,9951440810,9951604220,9954312422,9954779207,9956957027,9959336243,9960872906,9961684232,9962593580,9962924009,9971317505,9972679118,9972977075,9974448482,9975431639,9976421927,9978548564,9978689198,9979503011,9979769819,9979873550,9985745369,9986006000,9986495921,9989775659,9991145636]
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
