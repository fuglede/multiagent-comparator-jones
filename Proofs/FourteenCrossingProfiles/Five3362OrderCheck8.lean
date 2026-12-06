import Proofs.FourteenCrossingProfiles.Five3362Signing8
import Proofs.FourteenCrossingProfiles.Five3362Signing9

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects8 : (batchOrders 8).all rejects = true := by
  have batch : batchOrders 8 = [remainingOrders[8]!, remainingOrders[9]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing8, signing9, True.intro⟩

end Jones.FourteenCrossing.Five3362
