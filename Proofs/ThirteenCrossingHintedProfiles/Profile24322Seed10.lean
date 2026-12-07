import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed10Part0
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed10Part1
import Proofs.ThirteenCrossingHintedProfiles.Profile24322Seed10Part2

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem ordersFromSeed24322_10 : ordersFromReflectedSeeds 5 3 [2, 4, 3, 2, 2] seeds24322_10 =
    (orders24322.drop 4).take 21 := by
  change ordersFromReflectedSeeds 5 3 [2, 4, 3, 2, 2] (((seeds24322_10.drop 0).take 3) ++ ((seeds24322_10.drop 3).take 2) ++ ((seeds24322_10.drop 5).take 2)) = _
  simp only [ordersFromReflectedSeeds_append, ordersFromSeed24322_10_part0, ordersFromSeed24322_10_part1, ordersFromSeed24322_10_part2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
