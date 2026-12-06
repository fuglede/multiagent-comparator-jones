import Proofs.FourteenCrossingProfiles.Five3362Order207Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order207Slice235
import Proofs.FourteenCrossingProfiles.Five3362Order207Slice470

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing207 : rejects remainingOrders[207]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order207Slice0, order207Slice235, order207Slice470, True.intro⟩

end Jones.FourteenCrossing.Five3362
