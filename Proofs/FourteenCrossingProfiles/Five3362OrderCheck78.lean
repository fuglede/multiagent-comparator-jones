import Proofs.FourteenCrossingProfiles.Five3362Signing78
import Proofs.FourteenCrossingProfiles.Five3362Signing79

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects78 : (batchOrders 78).all rejects = true := by
  have batch : batchOrders 78 = [remainingOrders[78]!, remainingOrders[79]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing78, signing79, True.intro⟩

end Jones.FourteenCrossing.Five3362
