import Proofs.ThirteenCrossingHintedProfiles.Profile373Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile373Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows373_27_covered :
    ((rows373_27.map Prod.fst).all fun r =>
      (signedPackedCandidates4WithSlots r (hints373 r)).all finish373) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
