import Proofs.FourteenCrossingProfiles.Five3362Signing306
import Proofs.FourteenCrossingProfiles.Five3362Signing307

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects306 : (batchOrders 306).all rejects = true := by
  have batch : batchOrders 306 = [remainingOrders[306]!, remainingOrders[307]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing306, signing307, True.intro⟩

end Jones.FourteenCrossing.Five3362
