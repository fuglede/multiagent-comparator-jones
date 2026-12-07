import Proofs.FourteenCrossingProfiles.Five3362Signing170
import Proofs.FourteenCrossingProfiles.Five3362Signing171

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects170 : (batchOrders 170).all rejects = true := by
  have batch : batchOrders 170 = [remainingOrders[170]!, remainingOrders[171]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing170, signing171, True.intro⟩

end Jones.FourteenCrossing.Five3362
