import Proofs.ThirteenCrossingProfileBatches

/-! The four-strand multiplicity profile `[9,2,2]` has no surviving signings. -/

namespace Jones.ThirteenCrossing

private def profile : List Nat := [9,2,2]

private def seeds : List (List Nat) := [
  [0,0,0,0,0,1,0,0,0,0,1],
  [0,0,0,0,0,0,1,0,0,0,1],
  [0,0,0,0,0,0,0,1,0,0,1],
  [0,0,0,0,0,0,0,0,1,0,1]
]

private def orders : List (List Nat) := [
  [0,0,0,0,0,1,0,0,0,0,2,1,2],
  [0,0,0,0,0,0,1,0,0,0,2,1,2],
  [0,0,0,0,0,0,0,1,0,0,2,1,2],
  [0,0,0,0,0,0,0,0,1,0,2,1,2]
]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem complete : seeds = maximalRunSeeds profile 2 := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem exactOrders : ordersFromSeeds 3 2 profile seeds = orders := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checkedSignings :
    (orders.all fun r => (signedCandidates 3 r []).all (fun _ => false)) = true := by
  decide +kernel

theorem cover922 : OrdersCovered 3 (ordersFor 3 [9,2,2]) := by
  refine ordersCovered_of_checkedBatches 3 2 profile (by decide) (by decide) [seeds]
    (by simpa using complete) (fun _ => false) ?_ (fun _ impossible => by contradiction)
  simpa only [List.all_cons,List.all_nil,Bool.and_true,checkProfileBatch,exactOrders] using checkedSignings

end Jones.ThirteenCrossing
