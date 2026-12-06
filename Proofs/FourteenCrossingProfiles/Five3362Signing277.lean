import Proofs.FourteenCrossingProfiles.Five3362Order277Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order277Slice235

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing277 : rejects remainingOrders[277]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order277Slice0, order277Slice235, True.intro⟩

end Jones.FourteenCrossing.Five3362
