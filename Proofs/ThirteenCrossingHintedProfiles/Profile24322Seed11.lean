import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed11Part0
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed11Part1
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed11Part2

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem ordersFromSeed24322_11 : ordersFromReflectedSeeds 5 3 [2, 4, 3, 2, 2] seeds24322_11 =
    (orders24322.drop 25).take 42 := by
  change ordersFromReflectedSeeds 5 3 [2, 4, 3, 2, 2] (((seeds24322_11.drop 0).take 3) ++ ((seeds24322_11.drop 3).take 2) ++ ((seeds24322_11.drop 5).take 2)) = _
  simp only [ordersFromReflectedSeeds_append, ordersFromSeed24322_11_part0, ordersFromSeed24322_11_part1, ordersFromSeed24322_11_part2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
