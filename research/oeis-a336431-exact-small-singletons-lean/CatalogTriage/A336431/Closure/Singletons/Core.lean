import PracticalComplements.FiniteCore
import OMAStatements.S_oeis_a336431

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
