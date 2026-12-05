import Proofs.ThirteenCrossingEmptyProfiles.Profile274Seeds

namespace Jones.ThirteenCrossing.EmptyProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem empty274Last : ordersFromReflectedLastSeeds 3 [2,7,4] last274 = [] := by
  decide +kernel

end Jones.ThirteenCrossing.EmptyProfiles
