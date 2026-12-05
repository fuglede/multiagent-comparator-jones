import Proofs.ThirteenCrossingProfile823.FirstSignings
import Proofs.ThirteenCrossingProfile823.LastSignings

/-! The four-strand multiplicity profile `[8,2,3]` has no surviving signings. -/

namespace Jones.ThirteenCrossing

open Profile823

theorem cover823 : OrdersCovered 3 (ordersFor 3 [8,2,3]) := by
  refine ordersCovered_of_checkedBatches 3 2 profile (by decide) (by decide) [seeds]
    (by simpa using complete) (fun _ => false) ?_ (fun _ impossible => by contradiction)
  simp only [List.all_cons,List.all_nil,Bool.and_true,checkProfileBatch,exactOrders,
    List.all_append,checkFirstSignings,checkLastSignings]

end Jones.ThirteenCrossing
