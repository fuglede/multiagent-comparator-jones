import Proofs.FourteenCrossingProfiles.Five3362Order269Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order269Slice235

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing269 : rejects remainingOrders[269]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order269Slice0, order269Slice235, True.intro⟩

end Jones.FourteenCrossing.Five3362
