import CatalogTriage.EventResearch.Geometry.CyclicSecants

namespace Erdos101Secants

variable {b : ℕ} [NeZero b]

theorem links_through {s : Edge b} (hs : s.card=2) :
    ((links b).filter (fun l => s ∈ l)) = {link s, link (prev s)} := by
  classical
  have good (t : Edge b) (ht : t.card=2) : link t ∈ links b := by
    apply Finset.mem_image.mpr
    exact ⟨t,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ht⟩,rfl⟩
  have hprev : (prev s).card=2 := (shift_card _ s).trans hs
  ext l
  constructor
  · intro h
    obtain ⟨hm,inc⟩ := Finset.mem_filter.mp h
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hm
    rcases (incident_iff s t).mp inc with rfl | rfl <;> simp
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨good _ hs,(incident_iff ..).mpr (Or.inl rfl)⟩
    · exact Finset.mem_filter.mpr ⟨good _ hprev,(incident_iff ..).mpr (Or.inr rfl)⟩

theorem each_chord_has_two_extra (hb : 5 ≤ b) {s : Edge b} (hs : s.card=2) :
    ((links b).filter (fun l => s ∈ l)).card = 2 := by
  rw [links_through hs,Finset.card_pair]
  intro eq
  have same := link_injective hb hs eq
  have fixed : next s=s := (congrArg next same).trans (next_prev _)
  exact next_twice_ne hb hs (by rw [fixed,fixed])

theorem each_extra_has_two_disjoint_chords (hb : 5 ≤ b) {l : Finset (Edge b)}
    (hl : l ∈ links b) : ∃ s t : Edge b, s.card = 2 ∧ t.card = 2 ∧ Disjoint s t ∧ l = {s,t} := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
  have hc := (Finset.mem_powersetCard.mp hs).2
  exact ⟨s,next s,hc,(shift_card _ s).trans hc,disjoint_next hb hc,rfl⟩

#print axioms each_chord_has_two_extra
#print axioms each_extra_has_two_disjoint_chords

end Erdos101Secants
