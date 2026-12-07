import Proofs.FourteenCrossingProfiles.Five3362Signing80
import Proofs.FourteenCrossingProfiles.Five3362Signing81

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects80 : (batchOrders 80).all rejects = true := by
  have batch : batchOrders 80 = [remainingOrders[80]!, remainingOrders[81]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing80, signing81, True.intro⟩

end Jones.FourteenCrossing.Five3362
