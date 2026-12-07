import Proofs.ThirteenCrossingHintedProfiles.Profile373Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile373Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows373_17_covered :
    ((rows373_17.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints373 r)).all finish373) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
