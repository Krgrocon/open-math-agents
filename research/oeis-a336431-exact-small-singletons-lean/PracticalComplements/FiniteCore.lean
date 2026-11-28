import PracticalComplements.Defs

/-! Finite certificates for practical integers and practical complements. -/

namespace PracticalComplements.FiniteProof

private def covered (n last h : ℕ) : Prop :=
  ∀ m ≤ h, ∃ s : Finset ℕ, s ⊆ n.divisors ∧ (∀ i ∈ s, i≤last) ∧ m=∑ i ∈ s, i

private theorem extend {n last h d : ℕ} (hc : covered n last h) (hd : d∈n.divisors)
    (hi : last < d) (hg : d≤h+1) : covered n d (h+d) := by
  intro m hm
  by_cases hmh : m≤h
  · obtain ⟨s,hs,hl,ht⟩ := hc m hmh
    exact ⟨s,hs,fun i h => (hl i h).trans hi.le,ht⟩
  · obtain ⟨s,hs,hl,ht⟩ := hc (m-d) (by omega)
    have hnew : d∉s := fun h => (Nat.not_le_of_gt hi) (hl d h)
    refine ⟨insert d s, Finset.insert_subset hd hs, ?_, ?_⟩
    · intro i him
      rcases Finset.mem_insert.mp him with rfl|h
      · rfl
      · exact (hl i h).trans hi.le
    · rw [Finset.sum_insert hnew, ←ht]
      omega

def chain (n last h : ℕ) : List ℕ → Bool
  | [] => decide (n≤h)
  | d::ds => decide (last<d ∧ d≤h+1 ∧ n%d=0) && chain n d (h+d) ds

theorem chain_practical {n : ℕ} {ds : List ℕ} (hn : 0<n) (ht : chain n 0 0 ds = true) :
    practical n := by
  have go {last h} (xs : List ℕ) (hc : covered n last h) (hh : chain n last h xs = true) :
      practical n := by
    induction xs generalizing last h with
    | nil =>
      have hs : n≤h := of_decide_eq_true hh
      intro m hm
      obtain ⟨s,hs,_,ht⟩ := hc m (hm.trans hs)
      exact ⟨s,hs,ht⟩
    | cons d rest ih =>
      simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ih (extend hc (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hh.1.2.2,hn.ne'⟩)
        hh.1.1 hh.1.2.1) hh.2
  apply go ds _ ht
  intro m hm
  have : m=0 := by omega
  subst m
  exact ⟨∅,by simp,by simp,by simp⟩

def lowTotal (n gap : ℕ) : ℕ :=
  ∑ d ∈ (Finset.range (gap+1)).filter (fun d => n%d=0), d

def misses (n gap : ℕ) : Bool := decide (gap≤n ∧ lowTotal n gap < gap)

theorem misses_not_practical {n gap : ℕ} (h : misses n gap = true) : ¬ practical n := by
  obtain ⟨hle,hlt⟩ : gap≤n ∧ lowTotal n gap < gap := of_decide_eq_true h
  intro hp
  obtain ⟨s,hs,he⟩ := hp gap hle
  have sub : s ⊆ (Finset.range (gap+1)).filter (fun d => n%d=0) := by
    intro d hd
    have hm : d≤∑ i ∈ s, i := Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.mod_eq_zero_of_dvd (Nat.mem_divisors.mp (hs hd)).1⟩
  have hh : (∑ i ∈ s, i) ≤ lowTotal n gap := Finset.sum_le_sum_of_subset sub
  omega

abbrev Reject := ℕ × ℕ × List ℕ

def rejects (n : ℕ) (c : Reject) : Bool :=
  let t := c.1
  decide (0<t ∧ 2*t≤n) && misses t c.2.1 && chain (n-t) 0 0 c.2.2

theorem rejection {n : ℕ} {c : Reject} (h : rejects n c = true) : ¬qualifies n := by
  simp only [rejects, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hn
  have hs := chain_practical (by omega : 0 < n-c.1) h.2
  have hf := hn.2 (n-c.1) (by omega) (by omega) hs
  rw [show n-(n-c.1) = c.1 by omega] at hf
  exact misses_not_practical h.1.2 hf

def checkBlock (p stride start : ℕ) : List Reject → Bool
  | [] => true
  | row::rows =>
    let n := stride*start
    (decide (n<2) || n%p==0 || known.contains n || rejects n row) &&
      checkBlock p stride (start+1) rows

def Block (p stride lo hi : ℕ) : Prop :=
  ∀ j, lo≤j → j<hi → qualifies (stride*j) → ¬p∣stride*j → stride*j∈known

theorem checked_block {p stride lo hi : ℕ} (cs : List Reject) (hlen : hi=lo+cs.length)
    (h : checkBlock p stride lo cs = true) : Block p stride lo hi := by
  subst hi
  induction cs generalizing lo with
  | nil => intro j hj hk; simp at hk; omega
  | cons row rows ih =>
    simp only [checkBlock, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.contains_iff_mem] at h
    intro j hj hk hn hp
    by_cases hj0 : j=lo
    · subst j
      rcases h.1 with ((hh|hh)|hh)|hh
      · exact (Nat.not_lt_of_ge hn.1 hh).elim
      · exact (hp (Nat.dvd_of_mod_eq_zero hh)).elim
      · exact hh
      · exact (rejection hh hn).elim
    · exact ih h.2 j (by omega) (by simp only [List.length_cons] at hk; omega) hn hp

theorem join_blocks {p d l m h : ℕ} (a : Block p d l m) (b : Block p d m h) : Block p d l h := by
  intro j hj hk
  by_cases hm : j < m
  · exact a j hj hm
  · exact b j (by omega) hk

-- At t in [1,n/2], certify either that t is practical or that n−t is impractical.
abbrev Accept := ℕ × List ℕ

def checkAccept (n start : ℕ) : List Accept → Bool
  | [] => true
  | row::rows => (chain start 0 0 row.2 || misses (n-start) row.1) &&
      checkAccept n (start+1) rows

theorem checked_accept {n : ℕ} (hn : 2≤n) (rows : List Accept) (hlen : rows.length=n/2)
    (hr : checkAccept n 1 rows = true) : qualifies n := by
  have go (rs : List Accept) (lo : ℕ) (hh : checkAccept n lo rs = true) :
      ∀ t, lo≤t → t<lo+rs.length → 0<t → practical (n-t) → practical t := by
    induction rs generalizing lo with
    | nil => intro t h1 h2; simp at h2; omega
    | cons a as ih =>
      intro t ht hi hpos hp
      simp only [checkAccept, Bool.and_eq_true, Bool.or_eq_true] at hh
      by_cases he : t=lo
      · subst t
        rcases hh.1 with hc|hm
        · exact chain_practical hpos hc
        · exact (misses_not_practical hm hp).elim
      · exact ih (lo+1) hh.2 t (by omega) (by simp only [List.length_cons] at hi; omega) hpos hp
  refine ⟨hn, fun s hs hsn hp => ?_⟩
  exact go rows 1 hr (n-s) (by omega) (by omega) (by omega) (by simpa [show n-(n-s)=s by omega] using hp)

end PracticalComplements.FiniteProof
