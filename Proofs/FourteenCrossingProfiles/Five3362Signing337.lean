import Proofs.FourteenCrossingProfiles.Five3362Order337Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order337Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order337Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing337 : rejects remainingOrders[337]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order337Slice0, order337Slice235, order337Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
