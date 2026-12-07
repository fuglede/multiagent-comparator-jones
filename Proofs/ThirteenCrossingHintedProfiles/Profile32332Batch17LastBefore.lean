import Proofs.ThirteenCrossingHintedProfiles.Profile32332Hints
import Proofs.ThirteenCrossingHintedProfiles.Profile32332Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows32332_17_last_covered_before :
    (signedPackedCandidates6WithSlotsPart (rows32332_17.map Prod.fst)[1]! (hints32332 (rows32332_17.map Prod.fst)[1]!)
      64 false).all finish32332 = true := by
  have checked :
    (signedPackedCandidates6WithSlotsPart (rows32332_17.map Prod.fst)[1]! (hints32332 (rows32332_17.map Prod.fst)[1]!)
      64 false).all (finish32332AtOrder (rows32332_17.map Prod.fst)[1]!) = true := by
    decide +kernel
  exact List.all_eq_true.mpr (fun w h => finish32332_of_order (rows32332_17.map Prod.fst)[1]! w
    (List.all_eq_true.mp checked w h))

end Jones.ThirteenCrossing.HintedProfiles
