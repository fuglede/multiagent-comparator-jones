import Proofs.FourteenCrossingProfiles.Five3362Signing172
import Proofs.FourteenCrossingProfiles.Five3362Signing173

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects172 : (batchOrders 172).all rejects = true := by
  have batch : batchOrders 172 = [remainingOrders[172]!, remainingOrders[173]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing172, signing173, True.intro⟩

end Jones.FourteenCrossing.Five3362
