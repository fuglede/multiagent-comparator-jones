import Proofs.FourteenCrossingProfiles.Five3362Signing206
import Proofs.FourteenCrossingProfiles.Five3362Signing207

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects206 : (batchOrders 206).all rejects = true := by
  have batch : batchOrders 206 = [remainingOrders[206]!, remainingOrders[207]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing206, signing207, True.intro⟩

end Jones.FourteenCrossing.Five3362
