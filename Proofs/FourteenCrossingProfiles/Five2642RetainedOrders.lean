import Proofs.FourteenCrossingProfiles.Five2642FilterCheck0
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck40
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck80
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck120
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck160
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck200
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck240
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck280
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck320
import Proofs.FourteenCrossingProfiles.Five2642FilterCheck360

/-! Equality of the retained unsigned orders with their checked list. -/

namespace Jones.FourteenCrossing.Five2642

open ThirteenCrossing

private def filterSlices : List (List (List Nat)) := [
  (orders.drop 0).take 40,
  (orders.drop 40).take 40,
  (orders.drop 80).take 40,
  (orders.drop 120).take 40,
  (orders.drop 160).take 40,
  (orders.drop 200).take 40,
  (orders.drop 240).take 40,
  (orders.drop 280).take 40,
  (orders.drop 320).take 40,
  (orders.drop 360).take 23]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    orders.filter (fun r => !exclusions.contains r) = remainingOrders := by
  have partition : filterSlices.flatten = orders := by decide +kernel
  have filtered : filterSlices.map (fun rows => rows.filter (fun r => !exclusions.contains r)) = [
      (remainingOrders.drop 0).take 23,
      (remainingOrders.drop 23).take 33,
      (remainingOrders.drop 56).take 33,
      (remainingOrders.drop 89).take 31,
      (remainingOrders.drop 120).take 33,
      (remainingOrders.drop 153).take 30,
      (remainingOrders.drop 183).take 29,
      (remainingOrders.drop 212).take 29,
      (remainingOrders.drop 241).take 28,
      (remainingOrders.drop 269).take 15] := by
    simp only [filterSlices, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨filterCheck0, filterCheck40, filterCheck80, filterCheck120, filterCheck160, filterCheck200,
      filterCheck240, filterCheck280, filterCheck320, filterCheck360⟩
  rw [← partition, List.filter_flatten, filtered]
  decide +kernel

end Jones.FourteenCrossing.Five2642
