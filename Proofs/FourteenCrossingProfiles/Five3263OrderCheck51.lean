import Proofs.FourteenCrossingProfiles.Five3263Order51Slice0
import Proofs.FourteenCrossingProfiles.Five3263Order51Slice240
import Proofs.FourteenCrossingProfiles.Five3263Order51Slice480
import Proofs.FourteenCrossingProfiles.Five3263Order51Slice720

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects51 : (batchOrders 51).all rejects = true := by
  have batch : batchOrders 51 = [remainingOrders[51]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [240, 240, 240, 240])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order51Slice0, order51Slice240, order51Slice480, order51Slice720, True.intro⟩

end Jones.FourteenCrossing.Five3263
