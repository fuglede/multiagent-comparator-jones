import Proofs.FourteenCrossingProfiles.Five3362Signing344
import Proofs.FourteenCrossingProfiles.Five3362Signing345

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects344 : (batchOrders 344).all rejects = true := by
  have batch : batchOrders 344 = [remainingOrders[344]!, remainingOrders[345]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing344, signing345, True.intro⟩

end Jones.FourteenCrossing.Five3362
