import Proofs.FourteenCrossingProfiles.Five3362Order365Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order365Slice235

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing365 : rejects remainingOrders[365]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order365Slice0, order365Slice235, True.intro⟩

end Jones.FourteenCrossing.Five3362
