import Proofs.FourteenCrossingProfiles.Five3362Signing276
import Proofs.FourteenCrossingProfiles.Five3362Signing277

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects276 : (batchOrders 276).all rejects = true := by
  have batch : batchOrders 276 = [remainingOrders[276]!, remainingOrders[277]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing276, signing277, True.intro⟩

end Jones.FourteenCrossing.Five3362
