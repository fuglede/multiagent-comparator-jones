import Proofs.FourteenCrossingProfiles.Five3362Signing360
import Proofs.FourteenCrossingProfiles.Five3362Signing361

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects360 : (batchOrders 360).all rejects = true := by
  have batch : batchOrders 360 = [remainingOrders[360]!, remainingOrders[361]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing360, signing361, True.intro⟩

end Jones.FourteenCrossing.Five3362
