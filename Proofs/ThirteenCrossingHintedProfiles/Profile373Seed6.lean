import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed6Part0
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed6Part1
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed6Part2

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem ordersFromSeed373_6 : ordersFromReflectedLastSeeds 3 [3, 7, 3] seeds373_6 =
    (orders373.drop 112).take 109 := by
  change ordersFromReflectedLastSeeds 3 [3, 7, 3] (((seeds373_6.drop 0).take 1) ++ ((seeds373_6.drop 1).take 1) ++ ((seeds373_6.drop 2).take 1)) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromSeed373_6_part0, ordersFromSeed373_6_part1, ordersFromSeed373_6_part2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
