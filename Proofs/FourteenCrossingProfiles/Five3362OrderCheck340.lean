import Proofs.FourteenCrossingProfiles.Five3362Signing340
import Proofs.FourteenCrossingProfiles.Five3362Signing341

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects340 : (batchOrders 340).all rejects = true := by
  have batch : batchOrders 340 = [remainingOrders[340]!, remainingOrders[341]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing340, signing341, True.intro⟩

end Jones.FourteenCrossing.Five3362
