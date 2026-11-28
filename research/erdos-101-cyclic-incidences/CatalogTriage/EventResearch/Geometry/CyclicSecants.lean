import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination

namespace Erdos101Secants

variable {b : ℕ}
abbrev Edge (b : ℕ) := Finset (ZMod b)

def shift (a : ZMod b) (s : Edge b) : Edge b := s.image (· + a)
def Adj (s : Edge b) : Prop := ∃ x : ZMod b, s = {x,x+1}
noncomputable def stride (s : Edge b) : ZMod b := by classical exact if Adj s then 2 else 1
noncomputable def next (s : Edge b) := shift (stride s) s
noncomputable def prev (s : Edge b) := shift (-(stride s)) s

@[simp] theorem shift_zero (s : Edge b) : shift 0 s = s := by simp [shift]
theorem shift_shift (u v : ZMod b) (s : Edge b) : shift u (shift v s) = shift (v+u) s := by
  simp [shift, Finset.image_image, Function.comp_def, add_assoc]
@[simp] theorem shift_pair (u x y : ZMod b) : shift u {x,y} = {x+u,y+u} := by simp [shift]
theorem shift_card (u : ZMod b) (s : Edge b) : (shift u s).card = s.card := by
  apply Finset.card_image_of_injective
  exact add_left_injective u

theorem adj_forward {s : Edge b} (u : ZMod b) (h : Adj s) : Adj (shift u s) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x+u, by rw [shift_pair]; simp [add_assoc, add_comm]⟩

theorem adj_shift_iff (s : Edge b) (u : ZMod b) : Adj (shift u s) ↔ Adj s := by
  constructor
  · intro h
    simpa [shift_shift] using adj_forward (-u) h
  · exact adj_forward u

@[simp] theorem stride_shift (s : Edge b) (u : ZMod b) : stride (shift u s) = stride s := by
  classical
  simp [stride, adj_shift_iff]

@[simp] theorem prev_next (s : Edge b) : prev (next s) = s := by simp [next, prev, shift_shift]
@[simp] theorem next_prev (s : Edge b) : next (prev s) = s := by simp [next, prev, shift_shift]

theorem nz {k : ℕ} (hk : 0 < k) (hkb : k < b) : (k : ZMod b) ≠ 0 := by
  intro h
  exact (Nat.not_le_of_lt hkb) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp h))

theorem disjoint_next (hb : 5 ≤ b) {s : Edge b} (hs : s.card = 2) : Disjoint s (next s) := by
  classical
  have h1 : (1 : ZMod b) ≠ 0 := by simpa only [Nat.cast_one] using nz (b:=b) (k:=1) (by decide) (by omega)
  have h2 : (2 : ZMod b) ≠ 0 := nz (k:=2) (by decide) (by omega)
  have h3 : (3 : ZMod b) ≠ 0 := nz (k:=3) (by decide) (by omega)
  by_cases ha : Adj s
  · obtain ⟨x,e⟩ := ha
    have step : stride s = 2 := if_pos (show Adj s from ⟨x,e⟩)
    rw [next,step,e,shift_pair,Finset.disjoint_left]
    intro t ht hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
    rcases ht with h | h <;> rcases hu with g | g
    all_goals first | (apply h1; linear_combination h-g) | (apply h2; linear_combination h-g) | (apply h3; linear_combination h-g)
  · have step : stride s = 1 := if_neg ha
    rw [next,step,Finset.disjoint_left]
    intro t ht hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    have distinct : x ≠ x+1 := by intro e; apply h1; linear_combination -e
    apply ha
    refine ⟨x, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
    · intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hx
      · exact ht
    · simp [hs,distinct]

theorem next_twice_ne (hb : 5 ≤ b) {s : Edge b} (hs : s.card = 2) : next (next s) ≠ s := by
  classical
  have h2 : (2 : ZMod b) ≠ 0 := nz (k:=2) (by decide) (by omega)
  have h3 : (3 : ZMod b) ≠ 0 := nz (k:=3) (by decide) (by omega)
  have h4 : (4 : ZMod b) ≠ 0 := nz (k:=4) (by decide) (by omega)
  intro eq
  simp only [next,stride_shift,shift_shift] at eq
  by_cases ha : Adj s
  · obtain ⟨x,e⟩ := ha
    have step : stride s = 2 := if_pos (show Adj s from ⟨x,e⟩)
    rw [step,e,shift_pair] at eq
    have h : x+(2+2) ∈ ({x,x+1} : Edge b) := eq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h
    · apply h4; linear_combination h
    · apply h3; linear_combination h
  · have step : stride s = 1 := if_neg ha
    obtain ⟨x,y,_,e⟩ := Finset.card_eq_two.mp hs
    rw [step,e,shift_pair] at eq
    have h : x+(1+1) ∈ ({x,y} : Edge b) := eq ▸ Finset.mem_insert_self _ _
    have g : y+(1+1) ∈ ({x,y} : Edge b) := eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h g
    rcases h with h | h
    · apply h2; linear_combination h
    rcases g with g | g
    · apply h4; linear_combination h+g
    · apply h2; linear_combination g

noncomputable def link (s : Edge b) : Finset (Edge b) := {s,next s}

theorem link_injective (hb : 5 ≤ b) {s t : Edge b} (hs : s.card=2)
    (eq : link s = link t) : s = t := by
  have h : s ∈ link t := eq ▸ Finset.mem_insert_self _ _
  have g : t ∈ link s := eq.symm ▸ Finset.mem_insert_self _ _
  simp only [link,Finset.mem_insert,Finset.mem_singleton] at h g
  rcases h with h | h
  · exact h
  rcases g with g | g
  · exact g.symm
  exact False.elim (next_twice_ne hb hs (by rw [← g, ← h]))

noncomputable def links (b : ℕ) [NeZero b] : Finset (Finset (Edge b)) :=
  ((Finset.univ : Finset (ZMod b)).powersetCard 2).image link

theorem card_links (hb : 5 ≤ b) [NeZero b] : (links b).card = b.choose 2 := by
  rw [links,Finset.card_image_of_injOn]
  · simp [Finset.card_powersetCard,ZMod.card]
  · intro s hs t _ eq
    exact link_injective hb (Finset.mem_powersetCard.mp hs).2 eq

theorem incident_iff (s t : Edge b) : s ∈ link t ↔ t = s ∨ t = prev s := by
  simp only [link, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h,prev_next])
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (next_prev _).symm

#print axioms card_links
#print axioms disjoint_next
#print axioms next_twice_ne
#print axioms incident_iff

end Erdos101Secants
