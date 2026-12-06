import Proofs.FourteenCrossingProfiles.Five3362Signing310
import Proofs.FourteenCrossingProfiles.Five3362Signing311

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects310 : (batchOrders 310).all rejects = true := by
  have batch : batchOrders 310 = [remainingOrders[310]!, remainingOrders[311]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing310, signing311, True.intro⟩

end Jones.FourteenCrossing.Five3362
