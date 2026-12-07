import Proofs.FourteenCrossingProfiles.Five3362Signing154
import Proofs.FourteenCrossingProfiles.Five3362Signing155

namespace Jones.FourteenCrossing.Five3362

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rejects154 : (batchOrders 154).all rejects = true := by
  have batch : batchOrders 154 = [remainingOrders[154]!, remainingOrders[155]!] := by decide +kernel
  rw [batch]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨signing154, signing155, True.intro⟩

end Jones.FourteenCrossing.Five3362
