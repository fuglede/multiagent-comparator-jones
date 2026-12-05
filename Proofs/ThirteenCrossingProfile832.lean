import Proofs.ThirteenCrossingProfile832.SigningBatch0
import Proofs.ThirteenCrossingProfile832.SigningBatch1
import Proofs.ThirteenCrossingProfile832.SigningBatch2
import Proofs.ThirteenCrossingProfile832.SigningBatch3

/-! A checked signed cover and shortening for the four-strand profile `[8,3,2]`. -/

namespace Jones.ThirteenCrossing

open Profile832

theorem cover832 : OrdersCovered 3 (ordersFor 3 [8,3,2]) := by
  refine ordersCovered_of_checkedBatches 3 2 profile (by decide) (by decide) [seeds]
    (by simpa using complete) (checkShortening 4 3) ?_ (checkShortening_sound 4 3)
  simp only [List.all_cons,List.all_nil,checkProfileBatch,exactOrders,
    List.all_append,checkSignings0,checkSignings1,checkSignings2,checkSignings3,Bool.and_self]

end Jones.ThirteenCrossing
