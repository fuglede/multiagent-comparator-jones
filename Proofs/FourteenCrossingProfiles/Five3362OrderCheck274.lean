import Proofs.FourteenCrossingProfiles.Five3362Signing274
import Proofs.FourteenCrossingProfiles.Five3362Signing275

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects274 : (batchOrders 274).all rejects = true := by
  have batch : batchOrders 274 = [remainingOrders[274]!, remainingOrders[275]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing274, signing275, True.intro⟩

end Jones.FourteenCrossing.Five3362
