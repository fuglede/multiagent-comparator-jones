import Proofs.FourteenCrossingProfiles.Five3362Order17Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order17Slice235

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing17 : rejects remainingOrders[17]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order17Slice0, order17Slice235, True.intro⟩

end Jones.FourteenCrossing.Five3362
