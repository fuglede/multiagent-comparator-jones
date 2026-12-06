import Proofs.FourteenCrossingProfiles.Five3362Order286Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order286Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order286Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing286 : rejects remainingOrders[286]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order286Slice0, order286Slice235, order286Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
