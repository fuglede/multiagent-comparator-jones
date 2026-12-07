import Proofs.FourteenCrossingProfiles.Five3362Signing188
import Proofs.FourteenCrossingProfiles.Five3362Signing189

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects188 : (batchOrders 188).all rejects = true := by
  have batch : batchOrders 188 = [remainingOrders[188]!, remainingOrders[189]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing188, signing189, True.intro⟩

end Jones.FourteenCrossing.Five3362
