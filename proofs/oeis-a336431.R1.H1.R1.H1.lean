import OMAReductions.R_oeis_a336431_R1_H1_R1

namespace PracticalComplements

/-- The subset-sum definition of Nat.IsPractical, written with Mathlib Finsets. -/
def practical (n : ℕ) : Prop :=
  ∀ m, m ≤ n → ∃ s : Finset ℕ, s ⊆ n.divisors ∧ m = ∑ i ∈ s, i

def qualifies (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ s : ℕ, n ≤ 2*s → s < n → practical s → practical (n-s)

def known : List ℕ := [2,3,4,5,6,8,10,12,14,16,18,20,24,36,48,60,72,84,96,120]

end PracticalComplements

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

namespace HeptagonalSingletons

open OMA.S_oeis_a336431 PracticalComplements.FiniteProof

def g (k : ℤ) : ℤ := k*(5*k-3)/2

theorem sq_le_g (k : ℤ) : k*k ≤ g k := by
  unfold g
  apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<2)).2
  by_cases h : k≤0
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos h (by omega : k-1≤0)]
  · nlinarith [mul_nonneg (by omega : 0≤k) (by omega : 0≤k-1)]

def reject (n : ℕ) (w k : ℤ) (gap : ℕ) : Bool :=
  decide (k=w ∨ (n : ℤ)-g k≤0) || misses ((n : ℤ)-g k).toNat gap

theorem reject_sound {n gap : ℕ} {w k : ℤ} (h : reject n w k gap=true)
    (hk : k∈heptagonalIndices n) : k=w := by
  obtain ⟨t,⟨ht,hp⟩,he⟩ := hk
  change (n:ℤ)=(t:ℤ)+g k at he
  have hh : (n:ℤ)-g k=(t:ℤ) := by omega
  simp only [reject, Bool.or_eq_true, decide_eq_true_eq, hh, Int.toNat_natCast] at h
  rcases h with (h|h)|h
  · exact h
  · omega
  · exact (misses_not_practical h hp).elim

def scan (n : ℕ) (w start : ℤ) : List ℕ → Bool
  | [] => true
  | b::rest => reject n w start b && scan n w (start+1) rest

theorem scan_sound {n : ℕ} {w k start : ℤ} (gaps : List ℕ)
    (hs : scan n w start gaps=true) (hk : k∈heptagonalIndices n)
    (hl : start≤k) (hu : k<start+(gaps.length:ℤ)) : k=w := by
  induction gaps generalizing start with
  | nil => simp at hu; omega
  | cons b bs ih =>
    simp only [scan, Bool.and_eq_true] at hs
    by_cases he : start=k
    · subst start; exact reject_sound hs.1 hk
    · apply ih hs.2 (by omega)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
      omega

theorem representative {n t : ℕ} {w : ℤ} (ds : List ℕ) (ht : 0<t)
    (hc : chain t 0 0 ds=true) (he : (n:ℤ)=(t:ℤ)+g w) : w∈heptagonalIndices n :=
  ⟨t,⟨ht,chain_practical ht hc⟩,he⟩

theorem singleton_cert {n t : ℕ} {w : ℤ} (ds gaps : List ℕ) (hn : n<75^2)
    (ht : 0<t) (hc : chain t 0 0 ds=true) (he : (n:ℤ)=(t:ℤ)+g w)
    (hlen : gaps.length=151) (ok : scan n w (-75) gaps=true) :
    heptagonalIndices n = {w} := by
  apply Set.ext
  intro k
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hk
    obtain ⟨v,⟨hv,hp⟩,hnk⟩ := hk
    change (n:ℤ)=(v:ℤ)+g k at hnk
    have sq := sq_le_g k
    have upper : (n:ℤ)<5625 := by exact_mod_cast hn
    apply scan_sound gaps ok ⟨v,⟨hv,hp⟩,hnk⟩
    · by_contra! hbad
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show k-75≤0 by omega) (show k+75≤0 by omega)]
    · rw [hlen]
      norm_num
      by_contra! hbad
      nlinarith [mul_nonneg (show 0≤k-75 by omega) (show 0≤k+75 by omega)]
  · rintro rfl; exact representative ds ht hc he

end HeptagonalSingletons

namespace HeptagonalSingletons
open OMA.S_oeis_a336431


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_1 : heptagonalIndices 1 = {(0 : ℤ)} := by
  apply singleton_cert (t:=1) [1] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_3 : heptagonalIndices 3 = {(1 : ℤ)} := by
  apply singleton_cert (t:=2) [1,2] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_4 : heptagonalIndices 4 = {(0 : ℤ)} := by
  apply singleton_cert (t:=4) [1,2,4] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_7 : heptagonalIndices 7 = {(1 : ℤ)} := by
  apply singleton_cert (t:=6) [1,2,3] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_10 : heptagonalIndices 10 = {((-1) : ℤ)} := by
  apply singleton_cert (t:=6) [1,2,3] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_11 : heptagonalIndices 11 = {(2 : ℤ)} := by
  apply singleton_cert (t:=4) [1,2,4] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_14 : heptagonalIndices 14 = {((-2) : ℤ)} := by
  apply singleton_cert (t:=1) [1] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_18 : heptagonalIndices 18 = {(0 : ℤ)} := by
  apply singleton_cert (t:=18) [1,2,3,6,9] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_23 : heptagonalIndices 23 = {(2 : ℤ)} := by
  apply singleton_cert (t:=16) [1,2,4,8,16] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,4,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_26 : heptagonalIndices 26 = {(3 : ℤ)} := by
  apply singleton_cert (t:=8) [1,2,4,8] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_27 : heptagonalIndices 27 = {(2 : ℤ)} := by
  apply singleton_cert (t:=20) [1,2,4,5,10] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,4,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_44 : heptagonalIndices 44 = {((-1) : ℤ)} := by
  apply singleton_cert (t:=40) [1,2,4,5,8,10,20] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,8,2,2,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_51 : heptagonalIndices 51 = {((-3) : ℤ)} := by
  apply singleton_cert (t:=24) [1,2,3,4,6,8] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,4,2,2,4,8,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_53 : heptagonalIndices 53 = {((-2) : ℤ)} := by
  apply singleton_cert (t:=40) [1,2,4,5,8,10,20] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,2,2,8,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_65 : heptagonalIndices 65 = {(1 : ℤ)} := by
  apply singleton_cert (t:=64) [1,2,4,8,16,32,64] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,8,2,2,0,4,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_68 : heptagonalIndices 68 = {((-1) : ℤ)} := by
  apply singleton_cert (t:=64) [1,2,4,8,16,32,64] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,0,8,2,2,4,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_77 : heptagonalIndices 77 = {((-2) : ℤ)} := by
  apply singleton_cert (t:=64) [1,2,4,8,16,32,64] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,4,0,2,2,8,4,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_80 : heptagonalIndices 80 = {(0 : ℤ)} := by
  apply singleton_cert (t:=80) [1,2,4,5,8,10,16,20,40] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,2,2,8,0,2,2,4,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_92 : heptagonalIndices 92 = {((-1) : ℤ)} := by
  apply singleton_cert (t:=88) [1,2,4,8,11,22,44] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,2,2,0,8,2,2,4,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_125 : heptagonalIndices 125 = {((-2) : ℤ)} := by
  apply singleton_cert (t:=112) [1,2,4,7,8,14,16,28,56] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,4,0,2,2,8,4,2,2,4,8,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_143 : heptagonalIndices 143 = {(5 : ℤ)} := by
  apply singleton_cert (t:=88) [1,2,4,8,11,22,44] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,8,2,2,8,4,2,2,4,16,2,2,0,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_170 : heptagonalIndices 170 = {((-5) : ℤ)} := by
  apply singleton_cert (t:=100) [1,2,4,5,10,20,25,50] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,8,2,2,4,4,2,2,16,16,2,2,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_179 : heptagonalIndices 179 = {((-6) : ℤ)} := by
  apply singleton_cert (t:=80) [1,2,4,5,8,10,16,20,40] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,2,2,16,4,2,2,4,8,2,2,8,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_182 : heptagonalIndices 182 = {((-5) : ℤ)} := by
  apply singleton_cert (t:=112) [1,2,4,7,8,14,16,28,56] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,0,16,2,2,4,4,2,2,8,8,2,2,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_185 : heptagonalIndices 185 = {(6 : ℤ)} := by
  apply singleton_cert (t:=104) [1,2,4,8,13,26,52] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,8,4,2,2,4,8,2,2,16,4,2,2,4,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_191 : heptagonalIndices 191 = {(9 : ℤ)} := by
  apply singleton_cert (t:=2) [1,2] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,8,2,2,8,4,2,2,4,16,2,2,16,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_206 : heptagonalIndices 206 = {((-4) : ℤ)} := by
  apply singleton_cert (t:=160) [1,2,4,5,8,10,16,20,32,40,80] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,16,0,2,2,4,4,2,2,8,8,2,2,4,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_296 : heptagonalIndices 296 = {((-9) : ℤ)} := by
  apply singleton_cert (t:=80) [1,2,4,5,8,10,16,20,40] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,8,2,2,4,4,2,2,8,16,2,2,4,4,2,2,16,8,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_362 : heptagonalIndices 362 = {(12 : ℤ)} := by
  apply singleton_cert (t:=20) [1,2,4,5,10] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,4,4,2,2,8,8,2,2,4,4,2,2,16,16,2,2,4,4,2,2,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_383 : heptagonalIndices 383 = {((-11) : ℤ)} := by
  apply singleton_cert (t:=64) [1,2,4,8,16,32,64] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,4,2,2,4,8,2,2,8,4,2,2,4,16,2,2,16,4,2,2,4,8,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_425 : heptagonalIndices 425 = {((-10) : ℤ)} := by
  apply singleton_cert (t:=160) [1,2,4,5,8,10,16,20,32,40,80] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,2,2,8,4,2,2,4,8,2,2,16,4,2,2,4,16,2,2,8,4,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_437 : heptagonalIndices 437 = {((-7) : ℤ)} := by
  apply singleton_cert (t:=304) [1,2,4,8,16,19,38,76,152] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,8,2,2,0,4,2,2,4,16,2,2,8,4,2,2,4,8,2,2,16,4,2,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_674 : heptagonalIndices 674 = {(4 : ℤ)} := by
  apply singleton_cert (t:=640) [1,2,4,5,8,10,16,20,32,40,64,80,128,160,320] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,2,16,16,2,2,4,4,2,2,8,8,2,2,4,4,2,2,32,0,2,2,4,4,2,2,8,8,2,2,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_1340 : heptagonalIndices 1340 = {(15 : ℤ)} := by
  apply singleton_cert (t:=800) [1,2,4,5,8,10,16,20,25,32,40,50,80,100,160,200,400] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,4,2,2,32,8,2,2,4,4,2,2,8,32,2,2,4,4,2,2,16,43,2,2,4,4,2,2,8,16,2,2,4,4,2,2,0,8,2,2,4,4,2,2,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_1622 : heptagonalIndices 1622 = {(12 : ℤ)} := by
  apply singleton_cert (t:=1280) [1,2,4,5,8,10,16,20,32,40,64,80,128,160,256,320,640] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4,2,2,16,32,2,2,4,4,2,2,43,8,2,2,4,4,2,2,32,16,2,2,4,4,2,2,8,8,2,2,4,4,2,2,16,0,2,2,4,4,2,2,8,8,2,2,4,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_2273 : heptagonalIndices 2273 = {((-26) : ℤ)} := by
  apply singleton_cert (t:=544) [1,2,4,8,16,17,32,34,68,136,272] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,4,0,2,2,8,4,2,2,4,8,2,2,16,4,2,2,4,16,2,2,43,4,2,2,4,43,2,2,64,4,2,2,4,32,2,2,8,4,2,2,4,8,2,2,16,4,2,2,4,16,2,2,8,4,2,2,4,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_2558 : heptagonalIndices 2558 = {(28 : ℤ)} := by
  apply singleton_cert (t:=640) [1,2,4,5,8,10,16,20,32,40,64,80,128,160,320] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,8,8,2,2,4,4,2,2,32,16,2,2,4,4,2,2,8,43,2,2,4,4,2,2,16,32,2,2,4,4,2,2,43,8,2,2,4,4,2,2,64,16,2,2,4,4,2,2,8,8,2,2,4,4,2,2,16,0,2,2,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_3167 : heptagonalIndices 3167 = {(2 : ℤ)} := by
  apply singleton_cert (t:=3160) [1,2,4,5,8,10,20,40,79,158,316,395,632,790,1580] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,4,2,2,4,16,2,2,16,4,2,2,4,8,2,2,8,4,2,2,4,64,2,2,64,4,2,2,4,8,2,2,43,4,2,2,4,0,2,2,16,4,2,2,4,8,2,2,8,4,2,2,4,32,2,2,32,4,2,2,4,8,2,2,8,4,2,2,4,16,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem at_5591 : heptagonalIndices 5591 = {(34 : ℤ)} := by
  apply singleton_cert (t:=2752) [1,2,4,8,16,32,43,64,86,172,344,688,1376] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,2,2,16,4,2,2,4,8,2,2,8,4,2,2,4,64,2,2,32,4,2,2,4,8,2,2,43,4,2,2,4,91,2,2,16,4,2,2,4,8,2,2,8,4,2,2,4,32,2,2,64,4,2,2,4,8,2,2,8,4,2,2,4,16,2,2,91,4,2,2,4,43,2,2,8,4,2,2,4,0,2,2,32,4,2,2,4,8,2,2,8,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem all_listed {n : ℕ} (hn : n∈singletons) : (heptagonalIndices n).ncard=1 := by
  simp only [singletons, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [at_1, Set.ncard_singleton]
  · rw [at_3, Set.ncard_singleton]
  · rw [at_4, Set.ncard_singleton]
  · rw [at_7, Set.ncard_singleton]
  · rw [at_10, Set.ncard_singleton]
  · rw [at_11, Set.ncard_singleton]
  · rw [at_14, Set.ncard_singleton]
  · rw [at_18, Set.ncard_singleton]
  · rw [at_23, Set.ncard_singleton]
  · rw [at_26, Set.ncard_singleton]
  · rw [at_27, Set.ncard_singleton]
  · rw [at_44, Set.ncard_singleton]
  · rw [at_51, Set.ncard_singleton]
  · rw [at_53, Set.ncard_singleton]
  · rw [at_65, Set.ncard_singleton]
  · rw [at_68, Set.ncard_singleton]
  · rw [at_77, Set.ncard_singleton]
  · rw [at_80, Set.ncard_singleton]
  · rw [at_92, Set.ncard_singleton]
  · rw [at_125, Set.ncard_singleton]
  · rw [at_143, Set.ncard_singleton]
  · rw [at_170, Set.ncard_singleton]
  · rw [at_179, Set.ncard_singleton]
  · rw [at_182, Set.ncard_singleton]
  · rw [at_185, Set.ncard_singleton]
  · rw [at_191, Set.ncard_singleton]
  · rw [at_206, Set.ncard_singleton]
  · rw [at_296, Set.ncard_singleton]
  · rw [at_362, Set.ncard_singleton]
  · rw [at_383, Set.ncard_singleton]
  · rw [at_425, Set.ncard_singleton]
  · rw [at_437, Set.ncard_singleton]
  · rw [at_674, Set.ncard_singleton]
  · rw [at_1340, Set.ncard_singleton]
  · rw [at_1622, Set.ncard_singleton]
  · rw [at_2273, Set.ncard_singleton]
  · rw [at_2558, Set.ncard_singleton]
  · rw [at_3167, Set.ncard_singleton]
  · rw [at_5591, Set.ncard_singleton]

end HeptagonalSingletons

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

namespace HeptagonalSingletons

open OMA.S_oeis_a336431 HeptagonalAnnulus PracticalComplements.FiniteProof

def valueMask : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| valueMask xs

theorem bit_mem {n : ℕ} {xs : List ℕ} (h : (valueMask xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [valueMask] at h
  | cons x xs ih =>
    simp only [valueMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

abbrev PracticalMask (M : ℕ) : Prop :=
  ∀ t : ℕ, M.testBit t = true → 0 < t ∧ PracticalComplements.practical t

theorem union_practical {a b : ℕ} (ha : PracticalMask a) (hb : PracticalMask b) :
    PracticalMask (a ||| b) := by
  intro t h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha t) (hb t)

def goodChains (ds : List (ℕ × List ℕ)) : Bool :=
  ds.all fun (t,l) => decide (0 < t) && chain t 0 0 l

theorem practical_mask {ds : List (ℕ × List ℕ)} (h : goodChains ds = true) :
    PracticalMask (valueMask (ds.map Prod.fst)) := by
  intro t ht
  obtain ⟨⟨u,l⟩,hu,he⟩ := List.mem_map.mp (bit_mem ht)
  change u = t at he
  subst u
  have hh := List.all_eq_true.mp h (t,l) hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1,chain_practical hh.1 hh.2⟩

def shifted (M : ℕ) (k : ℤ) := M <<< (G k).toNat

private theorem shifted_witness {M n : ℕ} {k : ℤ} (hM : PracticalMask M)
    (h : (shifted M k).testBit n = true) : witness n k := by
  simp only [shifted, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ht,pt⟩ := hM _ h.2
  have hk : 0 ≤ G k := (abs_nonneg k).trans (abs_le_heptagonal k)
  refine ⟨n-(G k).toNat,ht,pt,?_⟩
  omega

/-- The first word records any shift. The second records intersections of distinct shifts. -/
def multiplicity (M : ℕ) : List ℤ → ℕ × ℕ
  | [] => (0,0)
  | k::ks =>
    let (one,two) := multiplicity M ks
    (shifted M k ||| one,(shifted M k &&& one) ||| two)

private theorem mult_sound {M n : ℕ} (hM : PracticalMask M) {ks : List ℤ} (hn : ks.Nodup) :
    ((multiplicity M ks).1.testBit n = true → ∃ x ∈ ks, witness n x) ∧
    ((multiplicity M ks).2.testBit n = true →
      ∃ x y : ℤ, x ≠ y ∧ witness n x ∧ witness n y) := by
  induction ks with
  | nil => simp [multiplicity]
  | cons k ks ih =>
    obtain ⟨hk,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hs,hd⟩ := ih ht
    constructor
    · intro h
      simp only [multiplicity, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨k,by simp,shifted_witness hM h⟩
      · obtain ⟨x,hx,hw⟩ := hs h
        exact ⟨x,List.mem_cons_of_mem _ hx,hw⟩
    · intro h
      simp only [multiplicity, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true] at h
      rcases h with ⟨h1,h2⟩ | h
      · obtain ⟨y,hy,hw⟩ := hs h2
        exact ⟨k,y,fun he => hk (he ▸ hy),shifted_witness hM h1,hw⟩
      · exact hd h

theorem two_of_mask {M n : ℕ} {ks : List ℤ} (hM : PracticalMask M) (hd : ks.Nodup)
    (hit : (multiplicity M ks).2.testBit n = true) : TwoPractical n := by
  obtain ⟨x,y,hxy,⟨t,ht,pt,ex⟩,⟨u,hu,pu,ey⟩⟩ := (mult_sound hM hd).2 hit
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

theorem universe_covered {w : ℕ} {xs : List ℕ} {M n : ℕ}
    (complete : ((valueMask xs ||| M) % 2^w) = 2^w-1)
    (small : n < w) (unlisted : n ∉ xs) : M.testBit n = true := by
  have h := congrArg (fun v : ℕ => v.testBit n) complete
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    decide_eq_true small, Bool.true_and] at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact (unlisted (bit_mem h)).elim
  · exact h

end HeptagonalSingletons

namespace HeptagonalSingletons
open OMA.S_oeis_a336431 HeptagonalAnnulus

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds0 : List (ℕ × List ℕ) := [(1,[1]),(2,[1,2]),(4,[1,2,4]),(6,[1,2,3]),(8,[1,2,4,8]),(12,[1,2,3,4,6]),(16,[1,2,4,8,16]),(18,[1,2,3,6,9]),(20,[1,2,4,5,10]),(24,[1,2,3,4,6,8]),(28,[1,2,4,7,14]),(30,[1,2,3,5,6,10,15]),(32,[1,2,4,8,16,32]),(36,[1,2,3,4,6,9,12]),(40,[1,2,4,5,8,10,20]),(42,[1,2,3,6,7,14,21]),(48,[1,2,3,4,6,8,12,16]),(54,[1,2,3,6,9,18,27]),(56,[1,2,4,7,8,14,28]),(60,[1,2,3,4,5,6,10,12,15,20]),(64,[1,2,4,8,16,32,64]),(66,[1,2,3,6,11,22,33]),(72,[1,2,3,4,6,8,9,12,18,24]),(78,[1,2,3,6,13,26,39])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm0 : PracticalMask 0x41051141051151151156 := by
  have em : valueMask (ds0.map Prod.fst) = 0x41051141051151151156 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds0) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds1 : List (ℕ × List ℕ) := [(80,[1,2,4,5,8,10,16,20,40]),(84,[1,2,3,4,6,7,12,14,21,28]),(88,[1,2,4,8,11,22,44]),(90,[1,2,3,5,6,9,10,15,18,30]),(96,[1,2,3,4,6,8,12,16,24,32]),(100,[1,2,4,5,10,20,25,50]),(104,[1,2,4,8,13,26,52]),(112,[1,2,4,7,8,14,16,28,56]),(120,[1,2,3,4,5,6,8,10,12,15,20,24,30]),(126,[1,2,3,6,7,9,14,18,21,42,63]),(128,[1,2,4,8,16,32,64,128]),(132,[1,2,3,4,6,11,12,22,33,44]),(140,[1,2,4,5,7,10,14,20,28,35,70]),(144,[1,2,3,4,6,8,9,12,16,18,24,36,48]),(156,[1,2,3,4,6,12,13,26,39,52]),(160,[1,2,4,5,8,10,16,20,32,40,80]),(162,[1,2,3,6,9,18,27,54,81]),(168,[1,2,3,4,6,7,8,12,14,21,24,28,42]),(176,[1,2,4,8,11,16,22,44,88]),(180,[1,2,3,4,5,6,9,10,12,15,18,20,30,36,45]),(192,[1,2,3,4,6,8,12,16,24,32,48,64]),(196,[1,2,4,7,14,28,49,98]),(200,[1,2,4,5,8,10,20,25,40,50,100]),(204,[1,2,3,4,6,12,17,34,51,68,102])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm1 : PracticalMask 0x1111001101051001101141010111051100000000000000000000 := by
  have em : valueMask (ds1.map Prod.fst) = 0x1111001101051001101141010111051100000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds1) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds2 : List (ℕ × List ℕ) := [(208,[1,2,4,8,13,16,26,52,104]),(216,[1,2,3,4,6,8,9,12,18,24,27,36,54,72]),(220,[1,2,4,5,10,11,20,22,44,55,110]),(224,[1,2,4,7,8,14,16,28,32,56,112]),(240,[1,2,3,4,5,6,8,10,12,15,16,20,24,30,40,48]),(256,[1,2,4,8,16,32,64,128,256]),(260,[1,2,4,5,10,13,20,26,52,65,130]),(264,[1,2,3,4,6,8,11,12,22,24,33,44,66,88]),(272,[1,2,4,8,16,17,34,68,136]),(276,[1,2,3,4,6,12,23,46,69,92,138]),(280,[1,2,4,5,7,8,10,14,20,28,35,40,56,70]),(288,[1,2,3,4,6,8,9,12,16,18,24,32,36,48,72]),(304,[1,2,4,8,16,19,38,76,152]),(306,[1,2,3,6,9,17,18,34,51,102,153]),(320,[1,2,4,5,8,10,16,20,32,40,64,80,160]),(330,[1,2,3,5,6,10,11,15,22,30,33,55,66,110]),(340,[1,2,4,5,10,17,20,34,68,85,170]),(352,[1,2,4,8,11,16,22,32,44,88,176]),(360,[1,2,3,4,5,6,8,9,10,12,15,18,20,24,30,36,40,45,60,72]),(364,[1,2,4,7,13,14,26,28,52,91,182]),(368,[1,2,4,8,16,23,46,92,184]),(380,[1,2,4,5,10,19,20,38,76,95,190]),(384,[1,2,3,4,6,8,12,16,24,32,48,64,96,128]),(390,[1,2,3,5,6,10,13,15,26,30,39,65,78,130])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm2 : PracticalMask 0x41100111010010040100050001011101110001000111010000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds2.map Prod.fst) = 0x41100111010010040100050001011101110001000111010000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds2) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds3 : List (ℕ × List ℕ) := [(392,[1,2,4,7,8,14,28,49,56,98,196]),(396,[1,2,3,4,6,9,11,12,18,22,33,36,44,66,99,132]),(400,[1,2,4,5,8,10,16,20,25,40,50,80,100,200]),(416,[1,2,4,8,13,16,26,32,52,104,208]),(432,[1,2,3,4,6,8,9,12,16,18,24,27,36,48,54,72,108]),(440,[1,2,4,5,8,10,11,20,22,40,44,55,88,110,220]),(448,[1,2,4,7,8,14,16,28,32,56,64,112,224]),(450,[1,2,3,5,6,9,10,15,18,25,30,45,50,75,90,150]),(456,[1,2,3,4,6,8,12,19,24,38,57,76,114,152]),(460,[1,2,4,5,10,20,23,46,92,115,230]),(464,[1,2,4,8,16,29,58,116,232]),(476,[1,2,4,7,14,17,28,34,68,119,238]),(480,[1,2,3,4,5,6,8,10,12,15,16,20,24,30,32,40,48,60,80,96]),(496,[1,2,4,8,16,31,62,124,248]),(500,[1,2,4,5,10,20,25,50,100,125,250]),(510,[1,2,3,5,6,10,15,17,30,34,51,85,102,170]),(512,[1,2,4,8,16,32,64,128,256,512]),(520,[1,2,4,5,8,10,13,20,26,40,52,65,104,130,260]),(544,[1,2,4,8,16,17,32,34,68,136,272]),(560,[1,2,4,5,7,8,10,14,16,20,28,35,40,56,70,80,112,140]),(576,[1,2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144]),(580,[1,2,4,5,10,20,29,58,116,145,290]),(608,[1,2,4,8,16,19,32,38,76,152,304]),(616,[1,2,4,7,8,11,14,22,28,44,56,77,88,154,308])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm3 : PracticalMask 0x10100000011000100010000010140110001100111050101000100011100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds3.map Prod.fst) = 0x10100000011000100010000010140110001100111050101000100011100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds3) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds4 : List (ℕ × List ℕ) := [(620,[1,2,4,5,10,20,31,62,124,155,310]),(640,[1,2,4,5,8,10,16,20,32,40,64,80,128,160,320]),(644,[1,2,4,7,14,23,28,46,92,161,322]),(660,[1,2,3,4,5,6,10,11,12,15,20,22,30,33,44,55,60,66,110,132,165]),(666,[1,2,3,6,9,18,37,74,111,222,333]),(672,[1,2,3,4,6,7,8,12,14,16,21,24,28,32,42,48,56,84,96,112,168]),(680,[1,2,4,5,8,10,17,20,34,40,68,85,136,170,340]),(696,[1,2,3,4,6,8,12,24,29,58,87,116,174,232]),(704,[1,2,4,8,11,16,22,32,44,64,88,176,352]),(728,[1,2,4,7,8,13,14,26,28,52,56,91,104,182,364]),(736,[1,2,4,8,16,23,32,46,92,184,368]),(740,[1,2,4,5,10,20,37,74,148,185,370]),(744,[1,2,3,4,6,8,12,24,31,62,93,124,186,248]),(750,[1,2,3,5,6,10,15,25,30,50,75,125,150,250,375]),(760,[1,2,4,5,8,10,19,20,38,40,76,95,152,190,380]),(768,[1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256]),(800,[1,2,4,5,8,10,16,20,25,32,40,50,80,100,160,200,400]),(816,[1,2,3,4,6,8,12,16,17,24,34,48,51,68,102,136,204,272]),(828,[1,2,3,4,6,9,12,18,23,36,46,69,92,138,207,276]),(832,[1,2,4,8,13,16,26,32,52,64,104,208,416]),(840,[1,2,3,4,5,6,7,8,10,12,14,15,20,21,24,28,30,35,40,42,56,60,70,84,105,120,140]),(864,[1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,72,96,108,144,216]),(880,[1,2,4,5,8,10,11,16,20,22,40,44,55,80,88,110,176,220]),(888,[1,2,3,4,6,8,12,24,37,74,111,148,222,296])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm4 : PracticalMask 0x1010001000001011001000100000001010041110100000101000101041000110000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds4.map Prod.fst) = 0x1010001000001011001000100000001010041110100000101000101041000110000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds4) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds5 : List (ℕ × List ℕ) := [(896,[1,2,4,7,8,14,16,28,32,56,64,112,128,224,448]),(900,[1,2,3,4,5,6,9,10,12,15,18,20,25,30,36,45,50,60,75,90,100,150,180]),(920,[1,2,4,5,8,10,20,23,40,46,92,115,184,230,460]),(928,[1,2,4,8,16,29,32,58,116,232,464]),(952,[1,2,4,7,8,14,17,28,34,56,68,119,136,238,476]),(960,[1,2,3,4,5,6,8,10,12,15,16,20,24,30,32,40,48,60,64,80,96,120,160,192]),(968,[1,2,4,8,11,22,44,88,121,242,484]),(980,[1,2,4,5,7,10,14,20,28,35,49,70,98,140,196,245,490]),(992,[1,2,4,8,16,31,32,62,124,248,496]),(1000,[1,2,4,5,8,10,20,25,40,50,100,125,200,250,500]),(1024,[1,2,4,8,16,32,64,128,256,512,1024]),(1026,[1,2,3,6,9,18,19,27,38,54,57,114,171,342,513]),(1040,[1,2,4,5,8,10,13,16,20,26,40,52,65,80,104,130,208,260]),(1056,[1,2,3,4,6,8,11,12,16,22,24,32,33,44,48,66,88,96,132,176,264]),(1080,[1,2,3,4,5,6,8,9,10,12,15,18,20,24,27,30,36,40,45,54,60,72,90,108,120,135,180]),(1088,[1,2,4,8,16,17,32,34,64,68,136,272,544]),(1104,[1,2,3,4,6,8,12,16,23,24,46,48,69,92,138,184,276,368]),(1120,[1,2,4,5,7,8,10,14,16,20,28,32,35,40,56,70,80,112,140,160,224,280]),(1122,[1,2,3,6,11,17,22,33,34,51,66,102,187,374,561]),(1144,[1,2,4,8,11,13,22,26,44,52,88,104,143,286,572]),(1152,[1,2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288]),(1160,[1,2,4,5,8,10,20,29,40,58,116,145,232,290,580]),(1176,[1,2,3,4,6,7,8,12,14,21,24,28,42,49,56,84,98,147,168,196,294]),(1184,[1,2,4,8,16,32,37,74,148,296,592])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm5 : PracticalMask 0x101000101010000050001000101000001000100050000010100100101010000010100001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds5.map Prod.fst) = 0x101000101010000050001000101000001000100050000010100100101010000010100001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds5) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds6 : List (ℕ × List ℕ) := [(1188,[1,2,3,4,6,9,11,12,18,22,27,33,36,44,54,66,99,108,132,198,297,396]),(1200,[1,2,3,4,5,6,8,10,12,15,16,20,24,25,30,40,48,50,60,75,80,100,120,150,200,240]),(1216,[1,2,4,8,16,19,32,38,64,76,152,304,608]),(1240,[1,2,4,5,8,10,20,31,40,62,124,155,248,310,620]),(1248,[1,2,3,4,6,8,12,13,16,24,26,32,39,48,52,78,96,104,156,208,312,416]),(1280,[1,2,4,5,8,10,16,20,32,40,64,80,128,160,256,320,640]),(1300,[1,2,4,5,10,13,20,25,26,50,52,65,100,130,260,325,650]),(1302,[1,2,3,6,7,14,21,31,42,62,93,186,217,434,651]),(1312,[1,2,4,8,16,32,41,82,164,328,656]),(1320,[1,2,3,4,5,6,8,10,11,12,15,20,22,24,30,33,40,44,55,60,66,88,110,120,132,165,220,264]),(1344,[1,2,3,4,6,7,8,12,14,16,21,24,28,32,42,48,56,64,84,96,112,168,192,224,336]),(1350,[1,2,3,5,6,9,10,15,18,25,27,30,45,50,54,75,90,135,150,225,270,450]),(1360,[1,2,4,5,8,10,16,17,20,34,40,68,80,85,136,170,272,340,680]),(1372,[1,2,4,7,14,28,49,98,196,343,686]),(1376,[1,2,4,8,16,32,43,86,172,344,688]),(1392,[1,2,3,4,6,8,12,16,24,29,48,58,87,116,174,232,348,464]),(1408,[1,2,4,8,11,16,22,32,44,64,88,128,176,352,704]),(1410,[1,2,3,5,6,10,15,30,47,94,141,235,282,470,705]),(1440,[1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,30,32,36,40,45,48,60,72,80,90,96,120,144,160,180,240]),(1456,[1,2,4,7,8,13,14,16,26,28,52,56,91,104,112,182,208,364,728]),(1472,[1,2,4,8,16,23,32,46,64,92,184,368,736]),(1480,[1,2,4,5,8,10,20,37,40,74,148,185,296,370,740]),(1504,[1,2,4,8,16,32,47,94,188,376,752]),(1536,[1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm6 : PracticalMask 0x1000000010000010100010001000000050001000110010041000001010050000100000001010000010001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds6.map Prod.fst) = 0x1000000010000010100010001000000050001000110010041000001010050000100000001010000010001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds6) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds7 : List (ℕ × List ℕ) := [(1568,[1,2,4,7,8,14,16,28,32,49,56,98,112,196,224,392,784]),(1600,[1,2,4,5,8,10,16,20,25,32,40,50,64,80,100,160,200,320,400,800]),(1632,[1,2,3,4,6,8,12,16,17,24,32,34,48,51,68,96,102,136,204,272,408,544]),(1640,[1,2,4,5,8,10,20,40,41,82,164,205,328,410,820]),(1664,[1,2,4,8,13,16,26,32,52,64,104,128,208,416,832]),(1696,[1,2,4,8,16,32,53,106,212,424,848]),(1700,[1,2,4,5,10,17,20,25,34,50,68,85,100,170,340,425,850]),(1720,[1,2,4,5,8,10,20,40,43,86,172,215,344,430,860]),(1728,[1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,96,108,144,192,216,288,432]),(1736,[1,2,4,7,8,14,28,31,56,62,124,217,248,434,868]),(1760,[1,2,4,5,8,10,11,16,20,22,32,40,44,55,80,88,110,160,176,220,352,440]),(1770,[1,2,3,5,6,10,15,30,59,118,177,295,354,590,885]),(1792,[1,2,4,7,8,14,16,28,32,56,64,112,128,224,256,448,896]),(1824,[1,2,3,4,6,8,12,16,19,24,32,38,48,57,76,96,114,152,228,304,456,608]),(1840,[1,2,4,5,8,10,16,20,23,40,46,80,92,115,184,230,368,460,920]),(1856,[1,2,4,8,16,29,32,58,64,116,232,464,928]),(1880,[1,2,4,5,8,10,20,40,47,94,188,235,376,470,940]),(1888,[1,2,4,8,16,32,59,118,236,472,944]),(1900,[1,2,4,5,10,19,20,25,38,50,76,95,100,190,380,475,950]),(1920,[1,2,3,4,5,6,8,10,12,15,16,20,24,30,32,40,48,60,64,80,96,120,128,160,192,240,320,384]),(1936,[1,2,4,8,11,16,22,44,88,121,176,242,484,968]),(1952,[1,2,4,8,16,32,61,122,244,488,976]),(1976,[1,2,4,8,13,19,26,38,52,76,104,152,247,494,988]),(1984,[1,2,4,8,16,31,32,62,64,124,248,496,992])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm7 : PracticalMask 0x10100000100010001000010010100000100010001000000010000040100000101010000110000000100000101000000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds7.map Prod.fst) = 0x10100000100010001000010010100000100010001000000010000040100000101010000110000000100000101000000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds7) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds8 : List (ℕ × List ℕ) := [(2000,[1,2,4,5,8,10,16,20,25,40,50,80,100,125,200,250,400,500,1000]),(2016,[1,2,3,4,6,7,8,9,12,14,16,18,21,24,28,32,36,42,48,56,63,72,84,96,112,126,144,168,224,252,288]),(2024,[1,2,4,8,11,22,23,44,46,88,92,184,253,506,1012]),(2048,[1,2,4,8,16,32,64,128,256,512,1024,2048]),(2080,[1,2,4,5,8,10,13,16,20,26,32,40,52,65,80,104,130,160,208,260,416,520]),(2112,[1,2,3,4,6,8,11,12,16,22,24,32,33,44,48,64,66,88,96,132,176,192,264,352,528]),(2120,[1,2,4,5,8,10,20,40,53,106,212,265,424,530,1060]),(2176,[1,2,4,8,16,17,32,34,64,68,128,136,272,544,1088]),(2196,[1,2,3,4,6,9,12,18,36,61,122,183,244,366,549,732]),(2208,[1,2,3,4,6,8,12,16,23,24,32,46,48,69,92,96,138,184,276,368,552,736]),(2240,[1,2,4,5,7,8,10,14,16,20,28,32,35,40,56,64,70,80,112,140,160,224,280,320,448,560]),(2280,[1,2,3,4,5,6,8,10,12,15,19,20,24,30,38,40,57,60,76,95,114,120,152,190,228,285,380,456]),(2304,[1,2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,256,288,384,576]),(2310,[1,2,3,5,6,7,10,11,14,15,21,22,30,33,35,42,55,66,70,77,105,110,154,165,210,231,330,385,462]),(2320,[1,2,4,5,8,10,16,20,29,40,58,80,116,145,232,290,464,580,1160]),(2368,[1,2,4,8,16,32,37,64,74,148,296,592,1184]),(2400,[1,2,3,4,5,6,8,10,12,15,16,20,24,25,30,32,40,48,50,60,75,80,96,100,120,150,160,200,240,300,400,480]),(2408,[1,2,4,7,8,14,28,43,56,86,172,301,344,602,1204]),(2432,[1,2,4,8,16,19,32,38,64,76,128,152,304,608,1216]),(2440,[1,2,4,5,8,10,20,40,61,122,244,305,488,610,1220]),(2464,[1,2,4,7,8,11,14,16,22,28,32,44,56,77,88,112,154,176,224,308,352,616,1232]),(2480,[1,2,4,5,8,10,16,20,31,40,62,80,124,155,248,310,496,620,1240]),(2496,[1,2,3,4,6,8,12,13,16,24,26,32,39,48,52,64,78,96,104,156,192,208,312,416,624]),(2500,[1,2,4,5,10,20,25,50,100,125,250,500,625,1250])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm8 : PracticalMask 0x11000100010000010100000101000000010000000000010041000001000000000100000001001000010000000000000101000000010000000100000101000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds8.map Prod.fst) = 0x11000100010000010100000101000000010000000000010041000001000000000100000001001000010000000000000101000000010000000100000101000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds8) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds9 : List (ℕ × List ℕ) := [(2520,[1,2,3,4,5,6,7,8,9,10,12,14,15,18,20,21,24,28,30,35,36,40,42,45,56,60,63,70,72,84,90,105,120,126,140,168,180,210,252,280,315]),(2552,[1,2,4,8,11,22,29,44,58,88,116,232,319,638,1276]),(2560,[1,2,4,5,8,10,16,20,32,40,64,80,128,160,256,320,512,640,1280]),(2576,[1,2,4,7,8,14,16,23,28,46,56,92,112,161,184,322,368,644,1288]),(2592,[1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,72,81,96,108,144,162,216,288,324,432,648]),(2600,[1,2,4,5,8,10,13,20,25,26,40,50,52,65,100,104,130,200,260,325,520,650]),(2624,[1,2,4,8,16,32,41,64,82,164,328,656,1312]),(2680,[1,2,4,5,8,10,20,40,67,134,268,335,536,670,1340]),(2688,[1,2,3,4,6,7,8,12,14,16,21,24,28,32,42,48,56,64,84,96,112,128,168,192,224,336,384,448,672]),(2720,[1,2,4,5,8,10,16,17,20,32,34,40,68,80,85,136,160,170,272,340,544,680]),(2752,[1,2,4,8,16,32,43,64,86,172,344,688,1376]),(2784,[1,2,3,4,6,8,12,16,24,29,32,48,58,87,96,116,174,232,348,464,696,928]),(2816,[1,2,4,8,11,16,22,32,44,64,88,128,176,256,352,704,1408]),(2840,[1,2,4,5,8,10,20,40,71,142,284,355,568,710,1420]),(2880,[1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,30,32,36,40,45,48,60,64,72,80,90,96,120,144,160,180,192,240,288,320,360,480]),(2912,[1,2,4,7,8,13,14,16,26,28,32,52,56,91,104,112,182,208,224,364,416,728,1456]),(2920,[1,2,4,5,8,10,20,40,73,146,292,365,584,730,1460]),(2944,[1,2,4,8,16,23,32,46,64,92,128,184,368,736,1472]),(2976,[1,2,3,4,6,8,12,16,24,31,32,48,62,93,96,124,186,248,372,496,744,992]),(2992,[1,2,4,8,11,16,17,22,34,44,68,88,136,176,187,272,374,748,1496]),(3008,[1,2,4,8,16,32,47,64,94,188,376,752,1504]),(3016,[1,2,4,8,13,26,29,52,58,104,116,232,377,754,1508]),(3040,[1,2,4,5,8,10,16,19,20,32,38,40,76,80,95,152,160,190,304,380,608,760,1520]),(3072,[1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1024])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm9 : PracticalMask 0x1000000010000010100010001000000010000010100000001000000000100000100000001000000010000000100000001010000000000000100000101000100010100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds9.map Prod.fst) = 0x1000000010000010100010001000000010000010100000001000000000100000100000001000000010000000100000001010000000000000100000101000100010100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds9) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds10 : List (ℕ × List ℕ) := [(3080,[1,2,4,5,7,8,10,11,14,20,22,28,35,40,44,55,56,70,77,88,110,140,154,220,280,308,385,440,616]),(3100,[1,2,4,5,10,20,25,31,50,62,100,124,155,310,620,775,1550]),(3136,[1,2,4,7,8,14,16,28,32,49,56,64,98,112,196,224,392,448,784,1568]),(3160,[1,2,4,5,8,10,20,40,79,158,316,395,632,790,1580]),(3168,[1,2,3,4,6,8,9,11,12,16,18,22,24,32,33,36,44,48,66,72,88,96,99,132,144,176,198,264,288,352,396,528]),(3200,[1,2,4,5,8,10,16,20,25,32,40,50,64,80,100,128,160,200,320,400,640,800,1600]),(3264,[1,2,3,4,6,8,12,16,17,24,32,34,48,51,64,68,96,102,136,192,204,272,408,544,816,1088]),(3280,[1,2,4,5,8,10,16,20,40,41,80,82,164,205,328,410,656,820,1640]),(3320,[1,2,4,5,8,10,20,40,83,166,332,415,664,830,1660]),(3328,[1,2,4,8,13,16,26,32,52,64,104,128,208,256,416,832,1664]),(3360,[1,2,3,4,5,6,7,8,10,12,14,15,16,20,21,24,28,30,32,35,40,42,48,56,60,70,80,84,96,105,112,120,140,160,168,210,224,240,280,336,420]),(3392,[1,2,4,8,16,32,53,64,106,212,424,848,1696]),(3400,[1,2,4,5,8,10,17,20,25,34,40,50,68,85,100,136,170,200,340,425,680,850,1700]),(3440,[1,2,4,5,8,10,16,20,40,43,80,86,172,215,344,430,688,860,1720]),(3456,[1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,96,108,128,144,192,216,288,384,432,576,864]),(3472,[1,2,4,7,8,14,16,28,31,56,62,112,124,217,248,434,496,868,1736]),(3520,[1,2,4,5,8,10,11,16,20,22,32,40,44,55,64,80,88,110,160,176,220,320,352,440,704,880]),(3552,[1,2,3,4,6,8,12,16,24,32,37,48,74,96,111,148,222,296,444,592,888,1184]),(3584,[1,2,4,7,8,14,16,28,32,56,64,112,128,224,256,448,512,896,1792]),(3648,[1,2,3,4,6,8,12,16,19,24,32,38,48,57,64,76,96,114,152,192,228,304,456,608,912,1216]),(3680,[1,2,4,5,8,10,16,20,23,32,40,46,80,92,115,160,184,230,368,460,736,920,1840]),(3700,[1,2,4,5,10,20,25,37,50,74,100,148,185,370,740,925,1850]),(3712,[1,2,4,8,16,29,32,58,64,116,128,232,464,928,1856]),(3744,[1,2,3,4,6,8,9,12,13,16,18,24,26,32,36,39,48,52,72,78,96,104,117,144,156,208,234,288,312,416,468,624,936])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm10 : PracticalMask 0x1000000010010000100000001000000000000000100000001000000010000000000010001000100000000010100000001000000010100000000010001000000000000000100000001010000010000000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds10.map Prod.fst) = 0x1000000010010000100000001000000000000000100000001000000010000000000010001000100000000010100000001000000010100000000010001000000000000000100000001010000010000000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds10) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds11 : List (ℕ × List ℕ) := [(3760,[1,2,4,5,8,10,16,20,40,47,80,94,188,235,376,470,752,940,1880]),(3776,[1,2,4,8,16,32,59,64,118,236,472,944,1888]),(3800,[1,2,4,5,8,10,19,20,25,38,40,50,76,95,100,152,190,200,380,475,760,950,1900]),(3808,[1,2,4,7,8,14,16,17,28,32,34,56,68,112,119,136,224,238,272,476,544,952,1904]),(3840,[1,2,3,4,5,6,8,10,12,15,16,20,24,30,32,40,48,60,64,80,96,120,128,160,192,240,256,320,384,480,640,768]),(3872,[1,2,4,8,11,16,22,32,44,88,121,176,242,352,484,968,1936]),(3888,[1,2,3,4,6,8,9,12,16,18,24,27,36,48,54,72,81,108,144,162,216,243,324,432,486,648,972]),(3904,[1,2,4,8,16,32,61,64,122,244,488,976,1952]),(3920,[1,2,4,5,7,8,10,14,16,20,28,35,40,49,56,70,80,98,112,140,196,245,280,392,490,560,784,980]),(3936,[1,2,3,4,6,8,12,16,24,32,41,48,82,96,123,164,246,328,492,656,984,1312]),(3952,[1,2,4,8,13,16,19,26,38,52,76,104,152,208,247,304,494,988,1976]),(3968,[1,2,4,8,16,31,32,62,64,124,128,248,496,992,1984]),(3984,[1,2,3,4,6,8,12,16,24,48,83,166,249,332,498,664,996,1328]),(4000,[1,2,4,5,8,10,16,20,25,32,40,50,80,100,125,160,200,250,400,500,800,1000,2000]),(4080,[1,2,3,4,5,6,8,10,12,15,16,17,20,24,30,34,40,48,51,60,68,80,85,102,120,136,170,204,240,255,272,340,408,510,680,816]),(4096,[1,2,4,8,16,32,64,128,256,512,1024,2048,4096]),(4128,[1,2,3,4,6,8,12,16,24,32,43,48,86,96,129,172,258,344,516,688,1032,1376]),(4160,[1,2,4,5,8,10,13,16,20,26,32,40,52,64,65,80,104,130,160,208,260,320,416,520,832,1040]),(4240,[1,2,4,5,8,10,16,20,40,53,80,106,212,265,424,530,848,1060,2120]),(4256,[1,2,4,7,8,14,16,19,28,32,38,56,76,112,133,152,224,266,304,532,608,1064,2128]),(4272,[1,2,3,4,6,8,12,16,24,48,89,178,267,356,534,712,1068,1424]),(4288,[1,2,4,8,16,32,64,67,134,268,536,1072,2144]),(4320,[1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,27,30,32,36,40,45,48,54,60,72,80,90,96,108,120,135,144,160,180,216,240,270,288,360,432,480,540]),(4480,[1,2,4,5,7,8,10,14,16,20,28,32,35,40,56,64,70,80,112,128,140,160,224,280,320,448,560,640,896,1120])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm11 : PracticalMask 0x10000000000000000000000000000000000000001000000010001000100010000000000000000000100000001000000010001000000000000000000010001000100010001000100010001000100000001000000010100000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds11.map Prod.fst) = 0x10000000000000000000000000000000000000001000000010001000100010000000000000000000100000001000000010001000000000000000000010001000100010001000100010001000100000001000000010100000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds11) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def ds12 : List (ℕ × List ℕ) := [(4512,[1,2,3,4,6,8,12,16,24,32,47,48,94,96,141,188,282,376,564,752,1128,1504]),(4544,[1,2,4,8,16,32,64,71,142,284,568,1136,2272]),(4600,[1,2,4,5,8,10,20,23,25,40,46,50,92,100,115,184,200,230,460,575,920,1150,2300]),(4640,[1,2,4,5,8,10,16,20,29,32,40,58,80,116,145,160,232,290,464,580,928,1160,2320]),(4672,[1,2,4,8,16,32,64,73,146,292,584,1168,2336]),(4720,[1,2,4,5,8,10,16,20,40,59,80,118,236,295,472,590,944,1180,2360]),(4736,[1,2,4,8,16,32,37,64,74,128,148,296,592,1184,2368]),(4760,[1,2,4,5,7,8,10,14,17,20,28,34,35,40,56,68,70,85,119,136,140,170,238,280,340,476,595,680,952,1190]),(4800,[1,2,3,4,5,6,8,10,12,15,16,20,24,25,30,32,40,48,50,60,64,75,80,96,100,120,150,160,192,200,240,300,320,400,480,600,800,960]),(4840,[1,2,4,5,8,10,11,20,22,40,44,55,88,110,121,220,242,440,484,605,968,1210,2420]),(4880,[1,2,4,5,8,10,16,20,40,61,80,122,244,305,488,610,976,1220,2440]),(4896,[1,2,3,4,6,8,9,12,16,17,18,24,32,34,36,48,51,68,72,96,102,136,144,153,204,272,288,306,408,544,612,816,1224]),(4960,[1,2,4,5,8,10,16,20,31,32,40,62,80,124,155,160,248,310,496,620,992,1240,2480]),(5056,[1,2,4,8,16,32,64,79,158,316,632,1264,2528]),(5412,[1,2,3,4,6,11,12,22,33,41,44,66,82,123,132,164,246,451,492,902,1353,1804])]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pm12 : PracticalMask 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000000001000100000000010000000001000000000100000100010000000000010000000100000000010000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have em : valueMask (ds12.map Prod.fst) = 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000000001000100000000010000000001000000000100000100010000000000010000000100000000010000000000000100000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
  rw [← em]
  exact practical_mask (ds:=ds12) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def positives : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000010000000000000001000100000000010000000001000000000100000100010000000000010000000100000000010000000000000100000001000000010000000000000000000000000000000000000001000000010001000100010000000000000000000100000001000000010001000000000000000000010001000100010001000100010001000100000001000000010100000100010001000000010010000100000001000000000000000100000001000000010000000000010001000100000000010100000001000000010100000000010001000000000000000100000001010000010000000010000101000000010000010100010001000000010000010100000001000000000100000100000001000000010000000100000001010000000000000100000101000100010100000001000011000100010000010100000101000000010000000000010041000001000000000100000001001000010000000000000101000000010000000100000101000100010100000100010001000010010100000100010001000000010000040100000101010000110000000100000101000000010000000100000001000000010000010100010001000000050001000110010041000001010050000100000001010000010001001101000101010000050001000101000001000100050000010100100101010000010100001101010001000001011001000100000001010041110100000101000101041000110000110100000011000100010000010140110001100111050101000100011141100111010010040100050001011101110001000111011111001101051001101141010111051141051141051151151156

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem pt : PracticalMask positives := (union_practical (union_practical (union_practical pm0 (union_practical pm1 pm2)) (union_practical pm3 (union_practical pm4 pm5))) (union_practical (union_practical pm6 (union_practical pm7 pm8)) (union_practical (union_practical pm9 pm10) (union_practical pm11 pm12))))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def shifts : List ℤ := [-46,-45,-44,-43,-42,-41,-40,-39,-38,-37,-36,-35,-34,-33,-32,-31,-30,-29,-28,-27,-26,-25,-24,-23,-22,-21,-20,-19,-18,-17,-16,-15,-14,-13,-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private def exceptions : List ℕ := [0,1,3,4,7,10,11,14,18,23,26,27,44,51,53,65,68,77,80,92,125,143,170,179,182,185,191,206,296,362,383,425,437,674,1340,1622,2273,2558,3167,5591]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem exceptions_eq (n : ℕ) : n ∈ exceptions ↔ n = 0 ∨ n ∈ singletons := by
  simp only [exceptions, singletons, List.mem_cons, List.not_mem_nil,
    Finset.mem_insert, Finset.mem_singleton, or_false]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem two_unlisted {n : ℕ} (hn : 0 < n) (hu : n ≤ 5591) (hnot : n ∉ singletons) :
    TwoPractical n := by
  apply two_of_mask pt (ks:=shifts) (by decide +kernel)
  exact universe_covered (w:=5592) (xs:=exceptions) (by decide +kernel) (by omega)
    (fun h => ((exceptions_eq n).1 h).elim (by omega) hnot)

end HeptagonalSingletons

namespace HeptagonalSingletons

open OMA.S_oeis_a336431 HeptagonalAnnulus

theorem all_small (n : ℕ) (hn : 0 < n) (hu : n ≤ 5591) :
    0 < (heptagonalIndices n).ncard ∧ ((heptagonalIndices n).ncard = 1 ↔ n ∈ singletons) := by
  by_cases hm : n ∈ singletons
  · have hc := all_listed hm
    rw [hc]
    exact ⟨by decide,iff_of_true rfl hm⟩
  · have hc := two_le_ncard (two_unlisted hn hu hm)
    exact ⟨by omega,⟨by omega,fun h => (hm h).elim⟩⟩

end HeptagonalSingletons

theorem OMA.solution : OMA.R_oeis_a336431_R1_H1_R1.H1 :=
  HeptagonalSingletons.all_small
