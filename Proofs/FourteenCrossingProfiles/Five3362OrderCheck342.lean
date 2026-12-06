import Proofs.FourteenCrossingProfiles.Five3362Signing342
import Proofs.FourteenCrossingProfiles.Five3362Signing343

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects342 : (batchOrders 342).all rejects = true := by
  have batch : batchOrders 342 = [remainingOrders[342]!, remainingOrders[343]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing342, signing343, True.intro⟩

end Jones.FourteenCrossing.Five3362
