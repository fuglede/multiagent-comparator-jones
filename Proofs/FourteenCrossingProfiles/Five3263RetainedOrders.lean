import Proofs.FourteenCrossingProfiles.Five3263FilterCheck0
import Proofs.FourteenCrossingProfiles.Five3263FilterCheck40
import Proofs.FourteenCrossingProfiles.Five3263FilterCheck80
import Proofs.FourteenCrossingProfiles.Five3263FilterCheck120
import Proofs.FourteenCrossingProfiles.Five3263FilterCheck160
import Proofs.FourteenCrossingProfiles.Five3263FilterCheck200

/-! Equality of the retained unsigned orders with their checked list. -/

namespace Jones.FourteenCrossing.Five3263

open ThirteenCrossing

private def filterSlices : List (List (List Nat)) := [
  (orders.drop 0).take 40,
  (orders.drop 40).take 40,
  (orders.drop 80).take 40,
  (orders.drop 120).take 40,
  (orders.drop 160).take 40,
  (orders.drop 200).take 38]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    orders.filter (fun r => !exclusions.contains r) = remainingOrders := by
  have partition : filterSlices.flatten = orders := by decide +kernel
  have filtered : filterSlices.map (fun rows => rows.filter (fun r => !exclusions.contains r)) = [
      (remainingOrders.drop 0).take 13,
      (remainingOrders.drop 13).take 21,
      (remainingOrders.drop 34).take 9,
      (remainingOrders.drop 43).take 27,
      (remainingOrders.drop 70).take 15,
      (remainingOrders.drop 85).take 28] := by
    simp only [filterSlices, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨filterCheck0, filterCheck40, filterCheck80, filterCheck120, filterCheck160, filterCheck200⟩
  rw [← partition, List.filter_flatten, filtered]
  decide +kernel

end Jones.FourteenCrossing.Five3263
