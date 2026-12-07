import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed23332_8_part1 : ordersFromReflectedSeeds 5 3 [2, 3, 3, 3, 2] ((seeds23332_8.drop 1).take 1) =
    (orders23332.drop 11).take 23 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
