import Proofs.ThirteenCrossingProfile52222.SigningOrder0
import Proofs.ThirteenCrossingProfile52222.SigningOrder1
import Proofs.ThirteenCrossingProfile52222.SigningOrder2
import Proofs.ThirteenCrossingProfile52222.SigningOrder3
import Proofs.ThirteenCrossingProfile52222.SigningOrder4
import Proofs.ThirteenCrossingProfile52222.SigningOrder5
import Proofs.ThirteenCrossingProfile52222.SigningOrder6
import Proofs.ThirteenCrossingProfile52222.SigningOrder7

/-! Detection for the six-strand profile `[5,2,2,2,2]`. -/

namespace Jones.ThirteenCrossing

open Profile52222

theorem cover52222 : OrdersCovered 5 (ordersFor 5 [5,2,2,2,2]) := by
  rw [orders_exact]
  refine ordersCovered_of_sixStrandPackedCheck orders knownResidual ?_ knownResidual_sound
  simp only [orders,List.all_cons,List.all_nil,
    checkOrder0,checkOrder1,checkOrder2,checkOrder3,checkOrder4,checkOrder5,checkOrder6,checkOrder7,Bool.and_self]

end Jones.ThirteenCrossing
