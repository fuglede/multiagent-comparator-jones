import Proofs.FourteenCrossingProfiles.Five3362Signing270
import Proofs.FourteenCrossingProfiles.Five3362Signing271

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects270 : (batchOrders 270).all rejects = true := by
  have batch : batchOrders 270 = [remainingOrders[270]!, remainingOrders[271]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing270, signing271, True.intro⟩

end Jones.FourteenCrossing.Five3362
