import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed6Part0
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed6Part1
import Proofs.ThirteenCrossingHintedProfiles.Profile23332Seed6Part2

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxRecDepth 8192 in
theorem ordersFromSeed23332_6 : ordersFromReflectedSeeds 5 3 [2, 3, 3, 3, 2] seeds23332_6 =
    (orders23332.drop 1).take 0 := by
  change ordersFromReflectedSeeds 5 3 [2, 3, 3, 3, 2] (((seeds23332_6.drop 0).take 1) ++ ((seeds23332_6.drop 1).take 1) ++ ((seeds23332_6.drop 2).take 1)) = _
  simp only [ordersFromReflectedSeeds_append, ordersFromSeed23332_6_part0, ordersFromSeed23332_6_part1, ordersFromSeed23332_6_part2]
  rfl

end Jones.ThirteenCrossing.HintedProfiles
