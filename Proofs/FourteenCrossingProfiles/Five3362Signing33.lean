import Proofs.FourteenCrossingProfiles.Five3362Order33Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order33Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order33Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing33 : rejects remainingOrders[33]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order33Slice0, order33Slice235, order33Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
