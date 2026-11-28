import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace Erdos101Secants
open Finset

theorem support_packing {P A : Type*} [DecidableEq P] [DecidableEq A]
    (points : Finset P) (supp : P → Finset A) (width load limit : ℕ)
    (nonempty : ∀ x ∈ points, (supp x).Nonempty)
    (size : ∀ x ∈ points, (supp x).card ≤ width)
    (used : ∀ i : A, (points.filter (fun x => i ∈ supp x)).card ≤ load)
    (bounded : ∀ u ⊆ points, (∀ x ∈ u, ∀ y ∈ u, x ≠ y → Disjoint (supp x) (supp y)) →
      u.card ≤ limit) : points.card ≤ limit * width * load := by
  classical
  let independent (u : Finset P) := ∀ x ∈ u, ∀ y ∈ u, x ≠ y → Disjoint (supp x) (supp y)
  let choices := points.powerset.filter independent
  have inhabit : ∅ ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [independent]⟩
  obtain ⟨u,hu,maximum⟩ := exists_max_image choices card ⟨∅,inhabit⟩
  obtain ⟨hsub,hi⟩ := mem_filter.mp hu
  have subset := mem_powerset.mp hsub
  let labels := u.biUnion supp
  have cover (x : P) (hx : x ∈ points) : ∃ i ∈ labels, i ∈ supp x := by
    by_cases mem : x ∈ u
    · obtain ⟨i,hit⟩ := nonempty x hx
      exact ⟨i,mem_biUnion.mpr ⟨x,mem,hit⟩,hit⟩
    by_contra! miss
    have dis (y : P) (hy : y ∈ u) : Disjoint (supp x) (supp y) := by
      apply disjoint_left.mpr
      intro i ix iy
      exact miss i (mem_biUnion.mpr ⟨y,hy,iy⟩) ix
    have bigger : insert x u ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx subset),?_⟩
      intro a ha b hb ne
      rcases mem_insert.mp ha with ea | ua
      · subst a
        rcases mem_insert.mp hb with eb | ub
        · exact False.elim (ne eb.symm)
        · exact dis _ ub
      · rcases mem_insert.mp hb with eb | ub
        · subst b
          exact (dis _ ua).symm
        · exact hi _ ua _ ub ne
    have too := maximum _ bigger
    rw [card_insert_of_notMem mem] at too
    omega
  have cl : labels.card ≤ limit * width := by
    calc
      labels.card ≤ ∑ x ∈ u, (supp x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ u, width := sum_le_sum (fun x hx => size x (subset hx))
      _ = u.card * width := by simp
      _ ≤ limit * width := Nat.mul_le_mul_right _ (bounded u subset hi)
  calc
    points.card ≤ (labels.biUnion (fun i => points.filter (fun x => i ∈ supp x))).card := by
      apply card_le_card
      intro x hx
      obtain ⟨i,hl,hx'⟩ := cover x hx
      exact mem_biUnion.mpr ⟨i,hl,mem_filter.mpr ⟨hx,hx'⟩⟩
    _ ≤ ∑ i ∈ labels, (points.filter (fun x => i ∈ supp x)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ labels, load := sum_le_sum (fun i _ => used i)
    _ = labels.card * load := by simp
    _ ≤ limit * width * load := Nat.mul_le_mul_right _ cl

#print axioms support_packing
end Erdos101Secants
