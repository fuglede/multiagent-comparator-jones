import Proofs.FourteenCrossingProfiles.Five2822StemCheck212First
import Proofs.FourteenCrossingProfiles.Five2822StemCheck212Rest
import Proofs.FourteenCrossingProfiles.FiveStemBatches

namespace Jones.FourteenCrossing.Five2822

open ThirteenCrossing

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem stemCheck212 : ordersFromReflectedLastSeeds 4 [2,8,2,2] (fiveStemBatch [2,8,2,2] 212 3) =
    (orders.drop 0).take 0 := by
  have split : fiveStemBatch [2,8,2,2] 212 3 =
      fiveStemBatch [2,8,2,2] 212 1 ++ fiveStemBatch [2,8,2,2] 213 2 := by
    simpa only [fiveStemBatch,List.drop_drop] using
      (List.take_add (l := (maximalRunSeedsFromTwo [2,8,2,2] 3).drop 212) (i := 1) (j := 2))
  rw [split,ordersFromReflectedLastSeeds_append,stemCheck212First,stemCheck212Rest]
  decide +kernel

end Jones.FourteenCrossing.Five2822
