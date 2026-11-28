import OnlyHard
import FinalCompactQueries
import SunPrimeRaceNumeric.HardHybridTotal

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321727.main) :=
  SunPrimePermutation.disproof_of_hard_sum
    (SunHardCompact.hardTotal_of_hybrid_rows SunHardCompact.all_compact_permutations)

#print axioms OMA.disproof
