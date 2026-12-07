import Proofs.FourteenCrossingProfiles.Five2462FilterCheck0
import Proofs.FourteenCrossingProfiles.Five2462FilterCheck45
import Proofs.FourteenCrossingProfiles.Five2462FilterCheck90
import Proofs.FourteenCrossingProfiles.Five2462FilterCheck135
import Proofs.FourteenCrossingProfiles.Five2462FilterCheck180
import Proofs.FourteenCrossingProfiles.Five2462FilterCheck225
import Proofs.FourteenCrossingProfiles.Five2462FilterCheck270

/-! Equality of the retained unsigned orders with their checked list. -/

namespace Jones.FourteenCrossing.Five2462

open ThirteenCrossing

private def filterSlices : List (List (List Nat)) := [
  (orders.drop 0).take 45,
  (orders.drop 45).take 45,
  (orders.drop 90).take 45,
  (orders.drop 135).take 45,
  (orders.drop 180).take 45,
  (orders.drop 225).take 45,
  (orders.drop 270).take 34]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    orders.filter (fun r => !(cyclicExclusions 4).contains r) = remainingOrders := by
  have partition : filterSlices.flatten = orders := by decide +kernel
  have filtered : filterSlices.map (fun rows => rows.filter (fun r => !(cyclicExclusions 4).contains r)) = [
      (remainingOrders.drop 0).take 34,
      (remainingOrders.drop 34).take 40,
      (remainingOrders.drop 74).take 36,
      (remainingOrders.drop 110).take 41,
      (remainingOrders.drop 151).take 38,
      (remainingOrders.drop 189).take 36,
      (remainingOrders.drop 225).take 24] := by
    simp only [filterSlices, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨filterCheck0, filterCheck45, filterCheck90, filterCheck135, filterCheck180, filterCheck225,
      filterCheck270⟩
  rw [← partition, List.filter_flatten, filtered]
  decide +kernel

end Jones.FourteenCrossing.Five2462
