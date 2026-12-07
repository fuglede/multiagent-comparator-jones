import Proofs.ThirteenCrossingHintedProfiles.Profile23242Last0
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Last1
import Proofs.ThirteenCrossingHintedProfiles.Profile23242Last2

namespace Jones.ThirteenCrossing.HintedProfiles

theorem ordersFromSeed23242_2 : ordersFromReflectedSeeds 5 3 [2,3,2,4,2] seeds23242_2 = orders23242 := by
  calc
    ordersFromReflectedSeeds 5 3 [2,3,2,4,2] seeds23242_2 =
        ordersFromReflectedLastSeeds 5 [2,3,2,4,2]
          (lastSeeds23242_0 ++ lastSeeds23242_1 ++ lastSeeds23242_2) := by
      unfold ordersFromReflectedSeeds
      congr 1
    _ = orders23242 := by
      simp only [ordersFromReflectedLastSeeds_append, ordersFromLast23242_0,
        ordersFromLast23242_1, ordersFromLast23242_2, List.nil_append]

end Jones.ThirteenCrossing.HintedProfiles
