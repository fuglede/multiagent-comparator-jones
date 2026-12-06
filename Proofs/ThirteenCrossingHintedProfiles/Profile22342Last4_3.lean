import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last4_3First
import Proofs.ThirteenCrossingHintedProfiles.Profile22342Last4_3Last

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem ordersFromLast22342_4_3 : ordersFromReflectedLastSeeds 5 [2, 2, 3, 4, 2] lastSeeds22342_4_3 =
    (orders22342.drop 49).take 14 := by
  have split : lastSeeds22342_4_3 = lastSeeds22342_4_3.take 3 ++ lastSeeds22342_4_3.drop 3 :=
    (List.take_append_drop 3 _).symm
  rw [split, ordersFromReflectedLastSeeds_append, ordersFromLast22342_4_3_first, ordersFromLast22342_4_3_last]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
