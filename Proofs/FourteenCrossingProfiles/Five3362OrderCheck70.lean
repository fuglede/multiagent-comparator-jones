import Proofs.FourteenCrossingProfiles.Five3362Signing70
import Proofs.FourteenCrossingProfiles.Five3362Signing71

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects70 : (batchOrders 70).all rejects = true := by
  have batch : batchOrders 70 = [remainingOrders[70]!, remainingOrders[71]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing70, signing71, True.intro⟩

end Jones.FourteenCrossing.Five3362
