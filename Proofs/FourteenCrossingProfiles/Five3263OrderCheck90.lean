import Proofs.FourteenCrossingProfiles.Five3263Order90Slice0
import Proofs.FourteenCrossingProfiles.Five3263Order90Slice240
import Proofs.FourteenCrossingProfiles.Five3263Order90Slice480
import Proofs.FourteenCrossingProfiles.Five3263Order90Slice720

namespace Jones.FourteenCrossing.Five3263

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects90 : (batchOrders 90).all rejects = true := by
  have batch : batchOrders 90 = [remainingOrders[90]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  apply FiveBandCases.checkOrder_of_signingSlices (sizes := [240, 240, 240, 240])
  · decide +kernel
  · simp only [consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨order90Slice0, order90Slice240, order90Slice480, order90Slice720, True.intro⟩

end Jones.FourteenCrossing.Five3263
