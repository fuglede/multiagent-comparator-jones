import Proofs.FourteenCrossingProfiles.Five3362Signing138
import Proofs.FourteenCrossingProfiles.Five3362Signing139

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects138 : (batchOrders 138).all rejects = true := by
  have batch : batchOrders 138 = [remainingOrders[138]!, remainingOrders[139]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing138, signing139, True.intro⟩

end Jones.FourteenCrossing.Five3362
