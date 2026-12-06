import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed5Part0
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed5Part1
import Proofs.ThirteenCrossingHintedProfiles.Profile373Seed5Part2

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem ordersFromSeed373_5 : ordersFromReflectedLastSeeds 3 [3, 7, 3] seeds373_5 =
    (orders373.drop 74).take 38 := by
  change ordersFromReflectedLastSeeds 3 [3, 7, 3] (((seeds373_5.drop 0).take 1) ++ ((seeds373_5.drop 1).take 1) ++ ((seeds373_5.drop 2).take 1)) = _
  simp only [ordersFromReflectedLastSeeds_append, ordersFromSeed373_5_part0, ordersFromSeed373_5_part1, ordersFromSeed373_5_part2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
