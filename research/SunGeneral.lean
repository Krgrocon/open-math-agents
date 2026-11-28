import Mathlib

/-!
# Distinct sums of two powers

This file proves Zhi-Wei Sun's general Conjecture 2 in OEIS A362743 and A362861.
The first theorem covers all sufficiently large integers when at least one base
is even. The second covers exactly the sufficiently large even integers when
both bases are odd. In each case representations are finite sets of numerical
summands, so distinctness concerns their values.

Sources: https://oeis.org/A362743 and https://oeis.org/A362861.
Main declarations: SunDistinctPowers.even_product and SunDistinctPowers.odd_bases.
-/

/-! A contiguous interval of subsums extends along disjoint geometric rows. -/

namespace SunDistinctPowers

def RepIn (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, P x) ∧ ∑ x ∈ s, x = n

def Covers (P : ℕ → Prop) (L W : ℕ) : Prop := ∀ n, L≤n → n≤L+W → RepIn P n

theorem RepIn.mono {P Q : ℕ → Prop} {n : ℕ} (h : RepIn P n) (hp : ∀ x, P x → Q x) :
    RepIn Q n := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun x hx => hp x (hs x hx),he⟩

private theorem add_row {P : ℕ → Prop} {L W : ℕ} (seed : Covers P L W) (r : Finset ℕ)
    (fresh : ∀ x∈r, ¬ P x) (small : ∀ x∈r, x≤W+1) :
    Covers (fun x => P x ∨ x∈r) L (W+∑ x∈r,x) := by
  classical
  induction r using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, add_zero, Finset.notMem_empty, or_false] using seed
  | @insert x r hx ih =>
    have hi := ih (fun y hy => fresh y (Finset.mem_insert_of_mem hy))
      (fun y hy => small y (Finset.mem_insert_of_mem hy))
    intro n hn htop
    rw [Finset.sum_insert hx] at htop
    by_cases fixed : n ≤ L+(W+∑ y∈r,y)
    · exact (hi n hn fixed).mono fun y hy => hy.imp_right Finset.mem_insert_of_mem
    · have hsm := small x (Finset.mem_insert_self x r)
      obtain ⟨s,hs,he⟩ := hi (n-x) (by omega) (by omega)
      have hxs : x ∉ s := fun h => (hs x h).elim (fresh x (Finset.mem_insert_self x r)) hx
      refine ⟨insert x s, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact (hs y hy).imp_right Finset.mem_insert_of_mem
      · rw [Finset.sum_insert hxs, he]; omega

def mass (rows : ℕ → Finset ℕ) (i : ℕ) : ℕ := ∑ j∈Finset.range i, ∑ x∈rows j, x

theorem extend_rows {P : ℕ → Prop} {L W : ℕ} (rows : ℕ → Finset ℕ)
    (seed : Covers (fun x => P x ∧ ∀ j, x∉rows j) L W)
    (members : ∀ i x, x∈rows i → P x)
    (apart : ∀ i j, i<j → Disjoint (rows i) (rows j))
    (small : ∀ i x, x∈rows i → x ≤ W+mass rows i+1)
    (positive : ∀ i, 0 < ∑ x∈rows i, x) : ∀ n≥L, RepIn P n := by
  let allow (i x : ℕ) := P x ∧ ∀ j, i≤j → x∉rows j
  have hc : ∀ i, Covers (allow i) L (W+mass rows i) := by
    intro i
    induction i with
    | zero => simpa [allow,mass] using seed
    | succ i ih =>
      have hf : ∀ x∈rows i, ¬allow i x := fun x hx hh => hh.2 i (le_refl i) hx
      have ha := add_row ih (rows i) hf (small i)
      intro n hn ht
      have hsub := ha n hn (by simpa [mass, Finset.sum_range_succ, Nat.add_assoc] using ht)
      apply hsub.mono
      intro x hx
      rcases hx with hh|hh
      · exact ⟨hh.1,fun j hj => hh.2 j (by omega)⟩
      · exact ⟨members i x hh,fun j hj => Finset.disjoint_left.mp (apart i j (by omega)) hh⟩
  have hm : ∀ i, i ≤ mass rows i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hstep : mass rows (i+1) = mass rows i + ∑ x∈rows i,x := by simp only [mass, Finset.sum_range_succ]
      have hpos := positive i
      omega
  intro n hn
  exact (hc n n hn (by have := hm n; omega)).mono fun _ h => h.1

theorem extend_geometric {P : ℕ → Prop} {L W A C k g : ℕ} (rows : ℕ → Finset ℕ)
    (hk : 2≤k) (hg : 0<g) (hW : k^A+C ≤ g*W)
    (seed : Covers (fun x => P x ∧ ∀ j, x∉rows j) L W)
    (members : ∀ i x, x∈rows i → P x)
    (apart : ∀ i j, i<j → Disjoint (rows i) (rows j))
    (upper : ∀ i x, x∈rows i → g*x ≤ k^(A+i)+C)
    (lower : ∀ i, (k-1)*k^(A+i) ≤ g*(∑ x∈rows i, x)) : ∀ n≥L, RepIn P n := by
  have grow : ∀ i, k^(A+i)+C ≤ g*(W+mass rows i) := by
    intro i
    induction i with
    | zero => simpa [mass] using hW
    | succ i ih =>
      have he : k^(A+(i+1)) = k^(A+i)+(k-1)*k^(A+i) := by
        rw [show A+(i+1)=(A+i)+1 by omega, pow_succ]
        calc
          k^(A+i)*k = (1+(k-1))*k^(A+i) := by rw [show 1+(k-1)=k by omega, Nat.mul_comm]
          _ = _ := by ring
      have hm : mass rows (i+1) = mass rows i + ∑ x∈rows i,x := by simp only [mass, Finset.sum_range_succ]
      have h := Nat.add_le_add ih (lower i)
      rw [he,hm,Nat.left_distrib, Nat.left_distrib]
      rw [Nat.left_distrib] at h
      omega
  apply extend_rows rows seed members apart
  · intro i x hx
    have h := (upper i x hx).trans (grow i)
    have := Nat.le_of_mul_le_mul_left h hg
    omega
  · intro i
    have hpos : 0 < (k-1)*k^(A+i) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    by_contra! hf
    have h := lower i
    rw [show (∑ x∈rows i,x)=0 by omega,mul_zero] at h
    omega

end SunDistinctPowers

namespace SunDistinctPowers
open Finset

private def column (k i j : ℕ) := if i%2=0 then j+1 else k-1+j+1
private def coordinate (k A i d j : ℕ) : ℕ×ℕ :=
  (if j<d then A+i+1 else A+i, column k i j)
private def row (k A i d : ℕ) :=
  (Finset.range (k-1)).image (coordinate k A i d)
private def rowBase (k m A i : ℕ) :=
  ∑ j ∈ range (k-1), (k^(A+i) + m^(column k i j))

private def slot (k A i : ℕ) (x : ℕ×ℕ) : Prop :=
  (x.1=A+i ∨ x.1=A+i+1) ∧
    (if i%2=0 then 1≤x.2 ∧ x.2≤k-1 else k-1<x.2 ∧ x.2≤2*(k-1))

private theorem in_slot {k A i d : ℕ} {x : ℕ×ℕ} (hx : x∈row k A i d) :
    slot k A i x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hj
  simp only [slot,coordinate,column]
  split_ifs <;> omega

private theorem separate_slots {k A i j : ℕ} (hij : i<j) (x : ℕ×ℕ)
    (hi : slot k A i x) (hj : slot k A j x) : False := by
  obtain ⟨hir,hic⟩ := hi
  obtain ⟨hjr,hjc⟩ := hj
  have he : j=i+1 := by omega
  by_cases hp : i%2=0
  · have hn : j%2≠0 := by omega
    simp [hp] at hic
    simp [hn] at hjc
    omega
  · have hn : j%2=0 := by omega
    simp [hp] at hic
    simp [hn] at hjc
    omega

private theorem row_sum (k m A i d : ℕ) (hk : 2≤k) (hd : d≤k-1) :
    (∑ x ∈ row k A i d, (k^x.1 + m^x.2)) =
      rowBase k m A i + d*((k-1)*k^(A+i)) := by
  have hinj : ∀ a∈range (k-1), ∀ b∈range (k-1),
      coordinate k A i d a=coordinate k A i d b → a=b := by
    intro a _ b _ h
    have he := congrArg Prod.snd h
    change column k i a=column k i b at he
    unfold column at he
    split at he <;> omega
  rw [row,Finset.sum_image hinj]
  have hv (j : ℕ) : (k^(coordinate k A i d j).1 + m^(coordinate k A i d j).2) =
      (k^(A+i)+m^(column k i j)) + (if j<d then (k-1)*k^(A+i) else 0) := by
    by_cases hj : j<d
    · simp only [coordinate,if_pos hj,pow_succ]
      have he : k=k-1+1 := by omega
      nlinarith only [congrArg (k^(A+i) * ·) he]
    · simp [coordinate,hj]
  simp_rw [hv]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [←Finset.sum_filter]
  have he : (range (k-1)).filter (·<d)=range d := by
    ext j
    simp
    omega
  rw [he]
  simp

private theorem switches (k m A L : ℕ) (hk : 2≤k) :
    ∃ B, ∀ t<k^L, ∃ F : Finset (ℕ×ℕ),
      (∀ x∈F, ∃ i<L, slot k A i x) ∧
      (∑ x ∈ F, (k^x.1 + m^x.2))=B+(k-1)*k^A*t := by
  induction L with
  | zero =>
    refine ⟨0,fun t ht => ⟨∅,by simp,?_⟩⟩
    simp only [pow_zero] at ht
    simp [show t=0 by omega]
  | succ L ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+rowBase k m A L,?_⟩
    intro t ht
    let q := k^L
    let d := t/q
    have hq : 0<q := pow_pos (by omega) _
    have hd : d<k := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [q,pow_succ,Nat.mul_comm] using ht)
    obtain ⟨F,hF,hSum⟩ := hB (t%q) (Nat.mod_lt _ hq)
    let R := row k A L d
    have hn : Disjoint F R := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,hx'⟩ := hF x hx
      exact separate_slots hi x hx' (in_slot hy)
    refine ⟨F ∪ R,?_,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · obtain ⟨i,hi,hs⟩ := hF x hx
        exact ⟨i,by omega,hs⟩
      · exact ⟨L,by omega,in_slot hx⟩
    · rw [Finset.sum_union hn,hSum]
      change _+(∑ x ∈ row k A L d, (k^x.1 + m^x.2))=_
      rw [row_sum k m A L d hk (by omega)]
      have he : (k-1)*k^A*t = (k-1)*k^A*(t%q) + d*((k-1)*k^(A+L)) := calc
        _ = (k-1)*k^A*(t%q+q*(t/q)) := by rw [Nat.mod_add_div]
        _ = _ := by dsimp [q,d]; rw [pow_add]; ring
      rw [he]
      omega

/-- Independent row switches realize a long arithmetic progression using only the indicated
bounded nonzero columns, leaving column zero and all higher columns free. -/
theorem switch_ap (k m A L : ℕ) (hk : 2≤k) :
    ∃ B, ∀ t<k^L, ∃ F : Finset (ℕ×ℕ),
      (∀ x∈F, A≤x.1 ∧ x.1≤A+L ∧ 1≤x.2 ∧ x.2≤2*(k-1)) ∧
      (∑ x ∈ F, (k^x.1 + m^x.2))=B+(k-1)*k^A*t := by
  obtain ⟨B,hB⟩ := switches k m A L hk
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨F,hF,hs⟩ := hB t ht
  refine ⟨F,?_,hs⟩
  intro x hx
  obtain ⟨i,hi,hr,hc⟩ := hF x hx
  split at hc <;> omega

/-- Sums from different rows or columns are distinct when all columns are smaller than
the first row power. This applies at once to switches, reserved column zero and tail rows. -/
theorem rectangle_inj {k m A M : ℕ} (hk : 2≤k) (hm : 2 ≤ m) (hsep : m^M<k^A) :
    Set.InjOn (fun x : ℕ×ℕ => k^x.1+m^x.2) {x | A≤x.1 ∧ x.2≤M} := by
  have hrow {x y : ℕ×ℕ} (hx : A≤x.1 ∧ x.2≤M) (hxy : x.1<y.1) :
      k^x.1+m^x.2 < k^y.1+m^y.2 := by
    have hsmall := ((Nat.pow_le_pow_right (by omega : 0 < m) hx.2).trans_lt hsep).trans_le
      (Nat.pow_le_pow_right (by omega : 0<k) hx.1)
    have hpow := Nat.pow_le_pow_right (by omega : 0<k) (by omega : x.1+1≤y.1)
    rw [pow_succ] at hpow
    have hbig := Nat.mul_le_mul_left (k^x.1) hk
    omega
  intro x hx y hy he
  change k^x.1+m^x.2 = k^y.1+m^y.2 at he
  have h : x.1=y.1 := by
    rcases lt_trichotomy x.1 y.1 with h|h|h
    · exact False.elim ((hrow hx h).ne he)
    · exact h
    · exact False.elim ((hrow hy h).ne he.symm)
  rw [h] at he
  exact Prod.ext h ((Nat.pow_right_injective (by omega : 1 < m)) (Nat.add_left_cancel he))

end SunDistinctPowers

namespace SunDistinctPowers
open Finset

/-- The unnormalized sum of the first j terms of the reserved column zero. -/
def reserved (k A j : ℕ) := ∑ i ∈ range j, (k^(A+i)+1)

theorem reserved_mono (k A : ℕ) : Monotone (reserved k A) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (by intros; omega)

private theorem gcd_step (k A : ℕ) (hk : 2≤k) :
    (k^A+1).gcd ((k-1)*k^A)=Nat.gcd 2 (k-1) := by
  have hc : (k^A).Coprime (k^A+1) := by simp
  rw [Nat.Coprime.gcd_mul_right_cancel_right _ hc]
  have h1 : k≡1 [MOD k-1] := Nat.modEq_sub (by omega)
  have h2 := (h1.pow A).add_right 1
  have h3 : k^A+1≡2 [MOD k-1] := by simpa using h2
  exact h3.gcd_eq

private theorem prefix_modEq (k A j : ℕ) (hk : 2≤k) :
    reserved k A j ≡ (k^A+1)*j [MOD (k-1)*k^A] := by
  induction j with
  | zero => simp [reserved,Nat.ModEq]
  | succ j ih =>
    have he := ((Nat.modEq_sub (by omega : 1≤k)).pow j).mul_left' (k^A)
    have he' : k^(A+j)+1 ≡ k^A+1 [MOD (k-1)*k^A] := by
      simpa [pow_add,mul_comm] using he.add_right 1
    change (∑ i ∈ range (j+1), (k^(A+i)+1)) ≡ _ [MOD _]
    rw [sum_range_succ,Nat.mul_succ]
    exact ih.add he'

private theorem residue_unit {v H : ℕ} (hH : 0<H) (hc : v.Coprime H) (x : ℕ) :
    ∃ j<H, v*j ≡ x [MOD H] := by
  let f (i : Fin H) : Fin H := ⟨(v*i.val)%H,Nat.mod_lt _ hH⟩
  have hi : Function.Injective f := by
    intro i j he
    have hm : v*i.val≡v*j.val [MOD H] := congrArg Fin.val he
    have hh := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one hm
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi ⟨x%H,Nat.mod_lt _ hH⟩
  exact ⟨j,j.isLt,congrArg Fin.val hj⟩

/-- Prefixes in column zero cover every allowable residue for the switching step. -/
theorem reserved_cover (k A g x : ℕ) (hk : 2≤k) (hg : 0<g)
    (hG : Nat.gcd 2 (k-1)=g) (hx : g∣x) :
    ∃ j < (k-1)*k^A/g, reserved k A j ≡ x [MOD (k-1)*k^A] := by
  let u := k^A+1
  let D := (k-1)*k^A
  have hgu : u.gcd D=g := (gcd_step k A hk).trans hG
  have h1 : g∣u := hgu ▸ Nat.gcd_dvd_left u D
  have h2 : g∣D := hgu ▸ Nat.gcd_dvd_right u D
  have hu : g*(u/g)=u := Nat.mul_div_cancel' h1
  have hD : g*(D/g)=D := Nat.mul_div_cancel' h2
  have hp : 0<D := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hh : 0<D/g := Nat.div_pos (Nat.le_of_dvd hp h2) hg
  have hc : (u/g).Coprime (D/g) := by
    have hc := Nat.coprime_div_gcd_div_gcd (m:=u) (n:=D) (by omega)
    rwa [hgu] at hc
  obtain ⟨j,hj,he⟩ := residue_unit hh hc (x/g)
  have hs := he.mul_left' g
  rw [←mul_assoc,hu,Nat.mul_div_cancel' hx,hD] at hs
  exact ⟨j,hj,(prefix_modEq k A j hk).trans hs⟩

end SunDistinctPowers

namespace SunDistinctPowers
open Finset

private def columnZero (A j : ℕ) := (range j).image (fun i => (A+i,0))

private theorem columnZero_sum (k m A j : ℕ) :
    (∑ x ∈ columnZero A j, (k^x.1+m^x.2))=reserved k A j := by
  unfold columnZero reserved
  rw [Finset.sum_image]
  · simp
  · intro a _ b _ he
    have h := congrArg Prod.fst he
    change A+a=A+b at h
    omega

private theorem normalize {k m g A n : ℕ} (hk : 2≤k) (hm : 2 ≤ m) (hg : 0<g)
    (hdiv : ∀ a b : ℕ, g∣k^a+m^b) (hsep : m^(3*(k-1))<k^A)
    (F : Finset (ℕ×ℕ)) (hF : ∀ x∈F, A≤x.1 ∧ x.2≤2*(k-1))
    (hs : (∑ x ∈ F, (k^x.1+m^x.2))=g*n) :
    RepIn (fun x => ∃ a≥A, ∃ b≤2*(k-1), g*x=k^a+m^b) n := by
  let val (x : ℕ×ℕ) := (k^x.1+m^x.2)/g
  have hv (x : ℕ×ℕ) : g*val x=k^x.1+m^x.2 := Nat.mul_div_cancel' (hdiv _ _)
  have hrect {x} (hx : x∈F) : A≤x.1 ∧ x.2≤3*(k-1) := by
    obtain ⟨h1,h2⟩ := hF x hx
    exact ⟨h1,by omega⟩
  have hi : ∀ x∈F, ∀ y∈F, val x=val y → x=y := by
    intro x hx y hy he
    apply rectangle_inj hk hm hsep (hrect hx) (hrect hy)
    exact (hv x).symm.trans ((congrArg (g*·) he).trans (hv y))
  refine ⟨F.image val,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x.1,(hF _ hx).1,x.2,(hF _ hx).2,hv x⟩
  · rw [sum_image hi]
    apply Nat.mul_left_cancel hg
    rw [Finset.mul_sum]
    simpa only [hv] using hs

/-- An interval of any prescribed width is representable in normalized units using
only low columns. The normalization works for even and odd pairs of bases alike. -/
theorem low_seed (k m g A W : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (hg : 0<g)
    (hG : Nat.gcd 2 (k-1)=g) (hdiv : ∀ a b : ℕ, g∣k^a+m^b)
    (hsep : m^(3*(k-1))<k^A) :
    ∃ L, Covers (fun x => ∃ a≥A, ∃ b≤2*(k-1), g*x=k^a+m^b) L W := by
  let D := (k-1)*k^A
  let S := reserved k A (D/g)
  let R := g*(S+W)+1
  have hD : 0<D := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  obtain ⟨B,hB⟩ := switch_ap k m A R hk
  obtain ⟨F₀,_,hF₀⟩ := hB 0 (pow_pos (by omega) _)
  have hBg : g∣B := by
    simp only [mul_zero,add_zero] at hF₀
    rw [←hF₀]
    exact Finset.dvd_sum (fun x _ => hdiv x.1 x.2)
  have hbase : g*(B/g)=B := Nat.mul_div_cancel' hBg
  refine ⟨B/g+S,?_⟩
  intro n hn hn'
  let y := g*n-B
  have hlo := Nat.mul_le_mul_left g hn
  rw [Nat.mul_add,hbase] at hlo
  have hspos : S≤g*S := Nat.le_mul_of_pos_left S hg
  have hlow : S≤y := by dsimp [y]; omega
  have hupper := Nat.mul_le_mul_left g hn'
  rw [Nat.add_assoc,Nat.mul_add,hbase] at hupper
  have hyhi : y≤g*(S+W) := by dsimp [y]; omega
  have hgY : g∣y := Nat.dvd_sub (dvd_mul_right ..) hBg
  obtain ⟨j,hj,hmod⟩ := reserved_cover k A g y hk hg hG hgY
  change j<D/g at hj
  have hs : reserved k A j≤y := (reserved_mono k A hj.le).trans hlow
  have hd : D∣y-reserved k A j := (Nat.modEq_iff_dvd' hs).mp hmod
  obtain ⟨t,ht⟩ := hd
  have hle : t≤y := by
    have := Nat.le_mul_of_pos_left t hD
    omega
  have htR : t<k^R := lt_trans (by dsimp [R]; omega : t<R) (Nat.lt_pow_self (by omega : 1<k))
  obtain ⟨F,hF,hSum⟩ := hB t htR
  have hdis : Disjoint F (columnZero A j) := by
    apply disjoint_left.mpr
    intro x hx h0
    obtain ⟨i,_,rfl⟩ := mem_image.mp h0
    have h := (hF _ hx).2.2.1
    exact (Nat.not_succ_le_zero 0) h
  apply normalize hk hm hg hdiv hsep (F∪columnZero A j)
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact ⟨(hF _ h).1,(hF _ h).2.2.2⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨by simp,by simp⟩
  · rw [Finset.sum_union hdis,hSum,columnZero_sum]
    change B+D*t+reserved k A j=g*n
    dsimp [y] at ht hs
    omega

end SunDistinctPowers

namespace SunDistinctPowers

/-- A long seed using low columns extends forever using the next `k-1` columns. -/
theorem from_low_columns {k m g A L W : ℕ} (hk : 2≤k) (hm : 2 ≤ m) (hg : 0<g)
    (hdiv : ∀ a b : ℕ, g∣k^a+m^b) (hsep : m^(3*(k-1))<k^A)
    (hW : k^A+m^(3*(k-1))≤g*W)
    (seed : Covers (fun x => ∃ a≥A, ∃ b≤2*(k-1), g*x=k^a+m^b) L W) :
    ∀ n≥L, RepIn (fun x => ∃ a b : ℕ, g*x=k^a+m^b) n := by
  classical
  let col (j : ℕ) := 2*(k-1)+1+j
  let value (i j : ℕ) := (k^(A+i)+m^(col j))/g
  let rows (i : ℕ) := (Finset.range (k-1)).image (value i)
  have eqv (i j : ℕ) : g*value i j=k^(A+i)+m^(col j) := by
    exact Nat.mul_div_cancel' (hdiv _ _)
  have hcol {j : ℕ} (hj : j∈Finset.range (k-1)) : col j ≤ 3*(k-1) := by
    have := Finset.mem_range.mp hj
    dsimp [col]; omega
  have inj := rectangle_inj hk hm hsep
  have same {i j d e : ℕ} (hd : d∈Finset.range (k-1)) (he : e∈Finset.range (k-1))
      (hv : value i d = value j e) : (A+i,col d)=(A+j,col e) := by
    apply inj (x₁:=(A+i,col d)) (x₂:=(A+j,col e)) ⟨by simp,hcol hd⟩ ⟨by simp,hcol he⟩
    change k^(A+i)+m^(col d)=k^(A+j)+m^(col e)
    rw [←eqv,←eqv,hv]
  apply extend_geometric rows hk hg hW
  · intro n hn ht
    apply (seed n hn ht).mono
    rintro x ⟨a,ha,b,hb,hx⟩
    refine ⟨⟨a,b,hx⟩,?_⟩
    intro i hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
    have hpair : (a,b)=(A+i,col j) := by
      apply inj (x₁:=(a,b)) (x₂:=(A+i,col j)) ⟨ha,by change b≤3*(k-1); omega⟩ ⟨by simp,hcol hj⟩
      change k^a+m^b=k^(A+i)+m^(col j)
      rw [←hx,←eqv,he]
    have := congrArg Prod.snd hpair
    change b=2*(k-1)+1+j at this
    omega
  · intro i x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨A+i,col j,eqv i j⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨d,hd,hh⟩ := Finset.mem_image.mp hx
    obtain ⟨e,he,hh'⟩ := Finset.mem_image.mp hy
    have := congrArg Prod.fst (same hd he (hh.trans hh'.symm))
    change A+i=A+j at this
    omega
  · intro i x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    rw [eqv]
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega : 0 < m) (hcol hj)) _
  · intro i
    have hsize : (rows i).card=k-1 := by
      change ((Finset.range (k-1)).image (value i)).card = k-1
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro d hd e he hde
      have := congrArg Prod.snd (same hd he hde)
      change 2*(k-1)+1+d=2*(k-1)+1+e at this
      omega
    calc
      (k-1)*k^(A+i) = ∑ _∈rows i, k^(A+i) := by simp [hsize]
      _ ≤ ∑ x∈rows i, g*x := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
        rw [eqv]; omega
      _ = g*∑ x∈rows i,x := (Finset.mul_sum _ _ _).symm

end SunDistinctPowers

namespace SunDistinctPowers
open Finset

/-- A representation by distinct positive summands of the specified form. -/
def PowerSum (k m n : ℕ) : Prop := RepIn (fun x => ∃ a b : ℕ, x=k^a+m^b) n

private theorem normalized_complete (k m g : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (hg : 0<g)
    (hG : Nat.gcd 2 (k-1)=g) (hdiv : ∀ a b : ℕ, g∣k^a+m^b) :
    ∃ N, ∀ n≥N, RepIn (fun x => ∃ a b : ℕ, g*x=k^a+m^b) n := by
  let A := m^(3*(k-1))
  let W := k^A + m^(3*(k-1))
  have hsep : m^(3*(k-1))<k^A := Nat.lt_pow_self (by omega : 1<k)
  obtain ⟨N,hN⟩ := low_seed k m g A W hk hm hg hG hdiv hsep
  exact ⟨N,from_low_columns hk hm hg hdiv hsep (Nat.le_mul_of_pos_left W hg) hN⟩

private theorem scale_terms {k m g n : ℕ} (hg : 0<g)
    (h : RepIn (fun x => ∃ a b : ℕ, g*x=k^a+m^b) n) : PowerSum k m (g*n) := by
  obtain ⟨F,hF,hs⟩ := h
  refine ⟨F.image (g*·),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hF _ hx
  · rw [sum_image (fun _ _ _ _ he => Nat.mul_left_cancel hg he),←Finset.mul_sum,hs]

private theorem even_first (k m : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (he : Even k) :
    ∃ N, ∀ n≥N, PowerSum k m n := by
  have hG : Nat.gcd 2 (k-1)=1 := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    obtain ⟨t,ht⟩ := he
    omega
  obtain ⟨N,hN⟩ := normalized_complete k m 1 hk hm (by decide) hG (by simp)
  exact ⟨N,fun n hn => by simpa [PowerSum] using hN n hn⟩

/-- Sun's general even-product assertion from OEIS A362743, Conjecture 2. -/
theorem even_product (k m : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (he : Even (k*m)) :
    ∃ N, ∀ n≥N, PowerSum k m n := by
  rcases Nat.even_mul.mp he with h|h
  · exact even_first k m hk hm h
  · obtain ⟨N,hN⟩ := even_first m k hm hk h
    refine ⟨N,fun n hn => (hN n hn).mono ?_⟩
    intro x hx
    obtain ⟨a,b,heq⟩ := hx
    exact ⟨b,a,heq.trans (Nat.add_comm ..)⟩

/-- For two odd bases, the sufficiently large representable numbers are exactly the even
numbers. In particular this gives the general even-integer assertion in A362861. -/
theorem odd_bases (k m : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (hko : Odd k) (hmo : Odd m) :
    ∃ N, ∀ n≥N, PowerSum k m n ↔ Even n := by
  have hG : Nat.gcd 2 (k-1)=2 := by
    apply Nat.gcd_eq_left
    obtain ⟨x,hx⟩ := hko
    omega
  have hd (a b : ℕ) : 2∣k^a+m^b :=
    even_iff_two_dvd.mp ((hko.pow (n:=a)).add_odd (hmo.pow (n:=b)))
  obtain ⟨N,hN⟩ := normalized_complete k m 2 hk hm (by decide) hG hd
  refine ⟨2*N,fun n hn => ⟨?_,?_⟩⟩
  · rintro ⟨F,hF,hs⟩
    rw [←hs]
    apply even_iff_two_dvd.mpr
    apply Finset.dvd_sum
    intro t ht
    obtain ⟨a,b,rfl⟩ := hF t ht
    exact hd a b
  · intro he
    obtain ⟨t,ht⟩ := even_iff_two_dvd.mp he
    rw [ht]
    exact scale_terms (by decide) (hN t (by omega))

end SunDistinctPowers

#print axioms SunDistinctPowers.even_product
#print axioms SunDistinctPowers.odd_bases
