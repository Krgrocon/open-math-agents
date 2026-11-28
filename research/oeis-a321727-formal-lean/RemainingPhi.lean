import PrimeRaceCounterexample
import SunPrimeRaceNumeric.P2
import Classes

namespace SunPrimePermutation

theorem disproof_of_one_exact_sum (h : signedPhi 8477 608981813029 = 17616) :
    ¬ (type_of% @OMA.S_oeis_a321727.main) :=
  disproof_of_meissel_certificates h SunPrimeNumeric.semiprime_exact

theorem disproof_of_leaf_totals
    (ho : ordinaryTotal 608981813029 8477 17 8477 = 57)
    (he : easyTotal 608981813029 8477 17 8477 = 9618)
    (hh : hardTotal 608981813029 8477 17 8477 = 7941) :
    ¬ (type_of% @OMA.S_oeis_a321727.main) := by
  apply disproof_of_one_exact_sum
  rw [phi_three_classes (a := 17) (cut := 8477) (by decide), ho, he, hh]
  decide

#print axioms disproof_of_one_exact_sum
#print axioms disproof_of_leaf_totals
end SunPrimePermutation
