import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seeds

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem ordersFromSeed24322_11_part0 : ordersFromReflectedSeeds 5 3 [2, 4, 3, 2, 2] ((seeds24322_11.drop 0).take 3) =
    (orders24322.drop 25).take 6 := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
