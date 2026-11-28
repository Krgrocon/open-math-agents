import OMAReductions.R_oeis_a336431_R1

namespace OMA.R_oeis_a336431_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 5591 →
  0 < (OMA.S_oeis_a336431.heptagonalIndices n).ncard ∧
  ((OMA.S_oeis_a336431.heptagonalIndices n).ncard = 1 ↔ n ∈ OMA.S_oeis_a336431.singletons)

def H2 : Prop := ∀ n : ℕ, 5591 < n → n ≤ 10^10 →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

def H3 : Prop := ∀ n : ℕ, 10^10 < n → n < 10^23 →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

def H4 : Prop := ∀ n : ℕ, 10^23 ≤ n →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336431_R1.H1 := by
  intro small lower middle tail n hn
  by_cases hs : n ≤ 5591
  · exact small n hn hs
  have count : 2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard := by
    by_cases hl : n ≤ 10^10
    · exact lower n (by omega) hl
    by_cases hu : n < 10^23
    · exact middle n (by omega) hu
    · exact tail n (by omega)
  have unlisted : n ∉ OMA.S_oeis_a336431.singletons := by
    intro h
    simp [OMA.S_oeis_a336431.singletons] at h
    omega
  exact ⟨by omega, ⟨by omega, fun h => (unlisted h).elim⟩⟩

end OMA.R_oeis_a336431_R1_H1_R1
