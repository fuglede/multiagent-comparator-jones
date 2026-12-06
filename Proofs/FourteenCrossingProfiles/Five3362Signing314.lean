import Proofs.FourteenCrossingProfiles.Five3362Order314Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order314Slice235

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing314 : rejects remainingOrders[314]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order314Slice0, order314Slice235, True.intro⟩

end Jones.FourteenCrossing.Five3362
