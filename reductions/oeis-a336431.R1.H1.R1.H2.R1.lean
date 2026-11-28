import OMAReductions.R_oeis_a336431_R1_H1_R1

namespace OMA.R_oeis_a336431_R1_H1_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 5591 < n → n ≤ 1000000 →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

def H2 : Prop := ∀ n : ℕ, 1000000 < n → n < 167772160 →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

def H3 : Prop := ∀ n : ℕ, 167772160 ≤ n → n < 2684354560 →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

def H4 : Prop := ∀ n : ℕ, 2684354560 ≤ n → n ≤ 10^10 →
  2 ≤ (OMA.S_oeis_a336431.heptagonalIndices n).ncard

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336431_R1_H1_R1.H2 := by
  intro first second third fourth n hn hu
  by_cases a : n ≤ 1000000
  · exact first n hn a
  by_cases b : n < 167772160
  · exact second n (by omega) b
  by_cases c : n < 2684354560
  · exact third n (by omega) c
  · exact fourth n (by omega) hu

end OMA.R_oeis_a336431_R1_H1_R1_H2_R1
