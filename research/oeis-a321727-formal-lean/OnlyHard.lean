import RemainingPhi
import OrdinaryComplete
import EasyClass
import SunPrimeRaceEasy.Complete

namespace SunPrimePermutation

theorem easy_exact : easyTotal 608981813029 8477 17 8477 = 9618 :=
  easy_as_double_sum.trans SunPrimeRaceEasy.easyPairs_value

theorem disproof_of_hard_sum (h : hardTotal 608981813029 8477 17 8477 = 7941) :
    ¬ (type_of% @OMA.S_oeis_a321727.main) :=
  disproof_of_leaf_totals OrdinaryData.ordinary_exact easy_exact h

#print axioms easy_exact
#print axioms disproof_of_hard_sum
end SunPrimePermutation
