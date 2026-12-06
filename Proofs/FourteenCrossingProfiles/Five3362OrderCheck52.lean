import Proofs.FourteenCrossingProfiles.Five3362Signing52
import Proofs.FourteenCrossingProfiles.Five3362Signing53

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects52 : (batchOrders 52).all rejects = true := by
  have batch : batchOrders 52 = [remainingOrders[52]!, remainingOrders[53]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing52, signing53, True.intro⟩

end Jones.FourteenCrossing.Five3362
