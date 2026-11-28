import Mathlib

/-!
# Counterexamples to Sun's two primitive representation conjectures

Zhi-Wei Sun proposed the two statements as Conjecture 3 in OEIS A362743
(May 1, 2023) and A362861 (May 5, 2023). The proof uses the number of
available exponent gaps, the minimum number of powers needed in base k,
and a parity argument at the base-three boundary.
-/

namespace SunPrimitiveDiagonal

/-- Split off all copies of `k^0` and divide the other powers by the base. -/
private theorem split_powers (k : ℕ) (e : List ℕ) : ∃ z : ℕ, ∃ ys : List ℕ,
    e.length=z+ys.length ∧ (e.map (k^·)).sum=z+k*(ys.map (k^·)).sum := by
  induction e with
  | nil => exact ⟨0,[],by simp,by simp⟩
  | cons a es ih =>
    obtain ⟨z,ys,hlen,hsum⟩ := ih
    cases a with
    | zero =>
      refine ⟨z+1,ys,?_,?_⟩
      · simp only [List.length_cons,hlen]; omega
      · simp only [List.map_cons,List.sum_cons,pow_zero,hsum]; omega
    | succ d =>
      refine ⟨z,d::ys,?_,?_⟩
      · simp only [List.length_cons,hlen]; omega
      · simp only [List.map_cons,List.sum_cons,hsum,pow_succ]; ring

/-- Writing `k^L-1` as a sum of individual powers requires at least `(k-1)*L` of them. -/
theorem digit_budget {k L : ℕ} (hk : 2≤k) (e : List ℕ)
    (h : (e.map (k^·)).sum = k^L-1) : (k-1)*L ≤ e.length := by
  induction L generalizing e with
  | zero => simp
  | succ L ih =>
    obtain ⟨z,ys,hlen,hsum⟩ := split_powers k e
    have hp : 0 < k^(L+1) := pow_pos (by omega) _
    have hfull : k*(ys.map (k^·)).sum + (z+1) = k*k^L := by
      rw [←pow_succ']; omega
    obtain ⟨t,ht⟩ : k∣z+1 := (Nat.dvd_add_iff_right (dvd_mul_right k _)).mpr ⟨k^L,hfull⟩
    have hpos : 0<t := by by_contra! hz; simp [show t=0 by omega] at ht
    have hq : (ys.map (k^·)).sum + t = k^L := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0<k)
      rwa [Nat.mul_add,←ht]
    let es := List.replicate (t-1) 0 ++ ys
    have hnew : (es.map (k^·)).sum=k^L-1 := by
      simp only [es,List.map_append,List.map_replicate,pow_zero,List.sum_append,List.sum_replicate,
        Nat.nsmul_eq_mul,mul_one]
      omega
    have hsmall := ih es hnew
    simp only [es,List.length_append,List.length_replicate] at hsmall
    have hex : k*(t-1) + k = k*t := by rw [←Nat.mul_succ,show (t-1).succ=t by omega]
    have hlo : t-1 ≤ k*(t-1) := by simpa using Nat.mul_le_mul_right (t-1) (show 1≤k by omega)
    rw [Nat.mul_succ,hlen]
    omega

end SunPrimitiveDiagonal

namespace SunPrimitiveDiagonal

/-- Distinct positive summands represented by a finset, with divisibility allowed only at equality. -/
def Primitive (k m n : ℕ) : Prop := ∃ s : Finset ℕ,
  (∀ x∈s, ∃ a b : ℕ, x=k^a+m^b) ∧
  (∀ x∈s, ∀ y∈s, x∣y → x=y) ∧ ∑ x∈s,x=n

theorem normalized_exponents {k : ℕ} {s : Finset ℕ}
    (terms : ∀ x∈s, ∃ a b : ℕ, x=k^a+k^b) :
    ∃ c d : ℕ→ℕ, ∀ x∈s, x=k^(c x)+k^(c x+d x) := by
  classical
  have hh : ∀ x∈s, ∃ c d : ℕ, x=k^c+k^(c+d) := by
    intro x hx
    obtain ⟨a,b,he⟩ := terms x hx
    rcases le_total a b with hab|hba
    · exact ⟨a,b-a,by simpa [show a+(b-a)=b by omega] using he⟩
    · exact ⟨b,a-b,by simpa [show b+(a-b)=a by omega, Nat.add_comm] using he⟩
  choose! c d he using hh
  exact ⟨c,d,he⟩

theorem gap_inj {k : ℕ} {s : Finset ℕ} {c d : ℕ→ℕ}
    (terms : ∀ x∈s, x=k^(c x)+k^(c x+d x))
    (primitive : ∀ x∈s, ∀ y∈s, x∣y → x=y) : Set.InjOn d (s : Set ℕ) := by
  have factor (x : ℕ) (hx : x∈s) : x=k^(c x)*(1+k^(d x)) := by
    calc
      x = _ := terms x hx
      _ = _ := by rw [pow_add]; ring
  have dir {x y : ℕ} (hx : x∈s) (hy : y∈s) (hd : d x=d y) (hc : c x≤c y) : x=y := by
    apply primitive x hx y hy
    calc
      x = k^(c x)*(1+k^(d y)) := (factor x hx).trans (by rw [hd])
      _ ∣ k^(c y)*(1+k^(d y)) := Nat.mul_dvd_mul_right (pow_dvd_pow k hc) _
      _ = y := (factor y hy).symm
  intro x hx y hy hd
  rcases le_total (c x) (c y) with hc|hc
  · exact dir hx hy hd hc
  · exact (dir hy hx hd.symm hc).symm

theorem gap_bounded {k L : ℕ} {s : Finset ℕ} {c d : ℕ→ℕ} (hk : 2≤k)
    (terms : ∀ x∈s, x=k^(c x)+k^(c x+d x)) (total : ∑ x∈s,x=k^L-1) {x : ℕ} (hx : x∈s) :
    c x+d x < L := by
  have hle : x ≤ ∑ y∈s,y := Finset.single_le_sum (fun y _ => Nat.zero_le y) hx
  have hbig : k^(c x+d x) ≤ x := (Nat.le_add_left _ (k^(c x))).trans_eq (terms x hx).symm
  have hpos : 0 < k^L := pow_pos (by omega) _
  by_contra! h
  have := Nat.pow_le_pow_right (by omega : 0<k) h
  omega

theorem exponent_list (k : ℕ) (s : Finset ℕ) (c d : ℕ→ℕ) : ∃ e : List ℕ,
    e.length=2*s.card ∧ (e.map (k^·)).sum = ∑ x∈s,(k^(c x)+k^(c x+d x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨e,hl,hs⟩ := ih
    refine ⟨c x :: (c x+d x) :: e,?_,?_⟩
    · simp only [List.length_cons,hl,Finset.card_insert_of_notMem hx]; omega
    · simp only [List.map_cons,List.sum_cons,hs,Finset.sum_insert hx]; omega

end SunPrimitiveDiagonal

namespace SunPrimitiveDiagonal

theorem diagonal_counterexample {k L : ℕ} (hk : 4≤k) (hL : 0<L) :
    ¬Primitive k k (k^L-1) := by
  classical
  rintro ⟨s,terms,prim,total⟩
  obtain ⟨c,d,hc⟩ := normalized_exponents terms
  have hmap : Set.MapsTo d (s : Set ℕ) (Finset.range L : Set ℕ) := by
    intro x hx
    have := gap_bounded (by omega : 2≤k) hc total hx
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card_of_injOn d hmap (gap_inj hc prim)
  rw [Finset.card_range] at hcard
  obtain ⟨e,hlen,hs⟩ := exponent_list k s c d
  have hsum : (e.map (k^·)).sum=k^L-1 := hs.trans ((Finset.sum_congr rfl (fun x hx => (hc x hx).symm)).trans total)
  have hneed := digit_budget (by omega : 2≤k) e hsum
  have hstrict : 2*L < (k-1)*L := Nat.mul_lt_mul_of_pos_right (by omega) hL
  omega

theorem power_subbases {k u v n : ℕ} (h : Primitive (k^u) (k^v) n) : Primitive k k n := by
  obtain ⟨s,hs,hp,ht⟩ := h
  refine ⟨s,?_,hp,ht⟩
  intro x hx
  obtain ⟨a,b,he⟩ := hs x hx
  exact ⟨u*a,v*b,by simpa only [pow_mul] using he⟩

theorem power_subbases_counterexample {k L : ℕ} (hk : 4≤k) (hL : 0<L) (u v : ℕ) :
    ¬Primitive (k^u) (k^v) (k^L-1) := fun h => diagonal_counterexample hk hL (power_subbases h)

theorem cofinal_four (B : ℕ) : ∃ n>B, ¬Primitive 4 4 n := by
  refine ⟨4^(B+1)-1, ?_, diagonal_counterexample (by decide) (by omega)⟩
  have h := Nat.lt_pow_self (n:=B+1) (by decide : 1<4)
  omega

theorem cofinal_five_even (B : ℕ) : ∃ n>B, Even n ∧ ¬Primitive 5 5 n := by
  refine ⟨5^(B+1)-1, ?_, ?_, diagonal_counterexample (by decide) (by omega)⟩
  · have h := Nat.lt_pow_self (n:=B+1) (by decide : 1<5)
    omega
  · obtain ⟨t,ht⟩ : Odd (5^(B+1)) := (show Odd 5 by decide).pow
    exact ⟨t,by omega⟩

theorem cofinal_five_indices (B : ℕ) : ∃ n>B, ¬Primitive 5 5 (2*n) := by
  obtain ⟨v,hv,⟨t,ht⟩,hn⟩ := cofinal_five_even (2*B)
  exact ⟨t,by omega,by simpa [show 2*t=v by omega] using hn⟩

end SunPrimitiveDiagonal

namespace SunPrimitiveDiagonal

open Finset

private def paint (d : ℕ) : ZMod 4 := if d%2 = 0 then 2 else 0

private theorem three_pow_mod_two (n : ℕ) : (3 : ZMod 4)^n = 3^(n%2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  rw [show (3 : ZMod 4)^2=1 by decide, one_pow, mul_one]

private theorem ternary_residue (a d : ℕ) :
    (3 : ZMod 4)^a + 3^(a+d) = paint d := by
  rw [pow_add, three_pow_mod_two a, three_pow_mod_two d]
  have h1 := Nat.mod_lt a (by decide : 0 < 2)
  have h2 := Nat.mod_lt d (by decide : 0 < 2)
  unfold paint
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
    rcases (show d%2=0 ∨ d%2=1 by omega) with hd|hd <;> rw [ha,hd] <;> decide

private theorem paint_sum (n : ℕ) :
    ∑ d ∈ range (2*n), paint d = 2*(n : ZMod 4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    simp only [paint, show (2*n)%2=0 by omega, show (2*n+1)%2=1 by omega]
    simp
    ring

/-- Saturating all exponent gaps for length 4t+2 forces residue 2 modulo 4. -/
theorem ternary_gap_parity (t : ℕ) (s : Finset ℕ) (a gap : ℕ → ℕ)
    (form : ∀ x∈s, x=3^(a x)+3^(a x+gap x))
    (inj : Set.InjOn gap (s : Set ℕ))
    (bounded : ∀ x∈s, gap x < 4*t+2)
    (large : 4*t+2 ≤ s.card) :
    (∑ x ∈ s, x) ≠ 3^(4*t+2)-1 := by
  intro he
  have full : s.image gap = range (4*t+2) := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
      exact mem_range.mpr (bounded x hx)
    · simpa only [card_range, card_image_of_injOn inj] using large
  have hsum : ∑ x ∈ s, (x : ZMod 4) = 2 := calc
    _ = ∑ x ∈ s, paint (gap x) := by
      apply sum_congr rfl
      intro x hx
      have hf := congrArg (fun y : ℕ => (y : ZMod 4)) (form x hx)
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ternary_residue] using hf
    _ = ∑ d ∈ s.image gap, paint d := (sum_image (f := paint) inj).symm
    _ = 2 := by
      rw [full, show 4*t+2=2*(2*t+1) by omega, paint_sum]
      push_cast
      calc
        2*(2*(t : ZMod 4)+1) = 4*(t : ZMod 4)+2 := by ring
        _ = 2 := by rw [show (4 : ZMod 4)=0 by decide]; simp
  have hp : 0 < (3 : ℕ)^(4*t+2) := by positivity
  have hf := congrArg (fun y : ℕ => (y : ZMod 4)) he
  simp only [Nat.cast_sum, Nat.cast_sub (by omega : 1≤3^(4*t+2)), Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat, three_pow_mod_two (4*t+2),
    show (4*t+2)%2=0 by omega, pow_zero, sub_self] at hf
  exact (by decide : (2 : ZMod 4) ≠ 0) (hsum.symm.trans hf)

end SunPrimitiveDiagonal

namespace SunPrimitiveDiagonal

/-- Radix three meets the digit-sum bound exactly, but parity of the gaps
excludes the lengths 2 modulo 4. -/
theorem ternary_counterexample (t : ℕ) : ¬ Primitive 3 3 (3^(4*t+2)-1) := by
  rintro ⟨s,terms,hprimitive,total⟩
  obtain ⟨c,d,hform⟩ := normalized_exponents terms
  obtain ⟨e,helen,hesum⟩ := exponent_list 3 s c d
  have hs : (e.map (3^·)).sum = 3^(4*t+2)-1 := calc
    _ = ∑ x ∈ s, (3^(c x)+3^(c x+d x)) := hesum
    _ = ∑ x ∈ s, x := Finset.sum_congr rfl (fun x hx => (hform x hx).symm)
    _ = _ := total
  have hbudget := digit_budget (by decide : 2 ≤ 3) e hs
  have hcard : 4*t+2 ≤ s.card := by omega
  apply ternary_gap_parity t s c d hform (gap_inj hform hprimitive) _ hcard total
  intro x hx
  have := gap_bounded (by decide : 2≤3) hform total hx
  omega

end SunPrimitiveDiagonal

namespace SunPrimitiveDiagonal

/-- Sun's Conjecture 3 in A362743, for bases with even product, is false. -/
theorem even_product_claim_false :
    ¬ (∀ k m : ℕ, 2≤k → 2 ≤ m → Even (k*m) →
      ∃ B : ℕ, ∀ n≥B, Primitive k m n) := by
  intro h
  obtain ⟨B,hB⟩ := h 4 4 (by decide) (by decide) (by decide)
  obtain ⟨n,hn,hex⟩ := cofinal_four B
  exact hex (hB n hn.le)

/-- Sun's Conjecture 3 in A362861, for even targets and odd bases, is false. -/
theorem odd_bases_claim_false :
    ¬ (∀ k m : ℕ, 2≤k → 2 ≤ m → Odd k → Odd m →
      ∃ B : ℕ, ∀ n≥B, Even n → Primitive k m n) := by
  intro h
  obtain ⟨B,hB⟩ := h 5 5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n,hn,he,hex⟩ := cofinal_five_even B
  exact hex (hB n hn.le he)

end SunPrimitiveDiagonal
