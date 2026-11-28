import Mathlib.Data.List.Basic

namespace Erdos101Secants

def clip (x : ℕ) := min x 3
theorem clipped_sum_le (l : List ℕ) : (l.map clip).sum ≤ 3*l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have hx : clip x ≤ 3 := Nat.min_le_right _ _
    omega

theorem clip_idempotent (x : ℕ) : clip (clip x) = clip x := by simp [clip]
theorem clip_list (l : List ℕ) : (l.map clip).map clip = l.map clip := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih,clip_idempotent]

theorem arc_sum (l : List ℕ) : clip (l.map clip).sum = clip l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold clip at ih ⊢
    omega

theorem compress {xs : List ℕ} (small : xs.length ≤ 12) (long : 36 < xs.sum) :
    ∃ ys : List ℕ, ys.length = xs.length ∧ ys.sum = 36 ∧ ys.map clip = xs.map clip := by
  have budget := clipped_sum_le xs
  have large : ∃ x ∈ xs, 3 ≤ x := by
    by_contra! none
    have eq : xs.map clip = xs := by
      calc
        xs.map clip = xs.map id := List.map_congr_left (fun x hx => Nat.min_eq_left (by have hn := none x hx; omega))
        _ = xs := List.map_id _
    rw [eq] at budget
    omega
  obtain ⟨x,hx,hlarge⟩ := large
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,
    List.length_cons] at budget small
  let a := u.map clip
  let c := v.map clip
  let z := 36-a.sum-c.sum
  have old : clip x=3 := Nat.min_eq_right hlarge
  have minz : 3 ≤ z := by dsimp [z,a,c]; omega
  refine ⟨a++z::c, ?_, ?_, ?_⟩
  · simp [a,c]
  · simp only [List.sum_append,List.sum_cons]
    dsimp [z,a,c]
    omega
  · simp only [a,c,List.map_append,List.map_cons,clip_list,show clip z = 3 from Nat.min_eq_right minz,old]

#print axioms compress
#print axioms arc_sum

end Erdos101Secants
