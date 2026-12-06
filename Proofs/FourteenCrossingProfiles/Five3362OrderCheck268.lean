import Proofs.FourteenCrossingProfiles.Five3362Signing268
import Proofs.FourteenCrossingProfiles.Five3362Signing269

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects268 : (batchOrders 268).all rejects = true := by
  have batch : batchOrders 268 = [remainingOrders[268]!, remainingOrders[269]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing268, signing269, True.intro⟩

end Jones.FourteenCrossing.Five3362
