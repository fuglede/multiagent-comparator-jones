import Proofs.FourteenCrossingProfiles.Five3362Order191Slice0
import Proofs.FourteenCrossingProfiles.Five3362Order191Slice235

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem signing191 : rejects remainingOrders[191]! = true := by
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [235, 235])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order191Slice0, order191Slice235, True.intro⟩

end Jones.FourteenCrossing.Five3362
