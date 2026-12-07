import Proofs.FourteenCrossingProfiles.Five3263Order100Slice0
import Proofs.FourteenCrossingProfiles.Five3263Order100Slice240

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects100 : (batchOrders 100).all rejects = true := by
  have batch : batchOrders 100 = [remainingOrders[100]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [240, 240])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order100Slice0, order100Slice240, True.intro⟩

end Jones.FourteenCrossing.Five3263
