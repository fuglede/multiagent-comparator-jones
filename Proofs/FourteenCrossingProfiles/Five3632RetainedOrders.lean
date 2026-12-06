import Proofs.FourteenCrossingProfiles.Five3632FilterCheck0
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck45
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck90
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck135
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck180
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck225
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck270
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck315
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck360
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck405
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck450
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck495
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck540
import Proofs.FourteenCrossingProfiles.Five3632FilterCheck585

/-! Equality of the retained unsigned orders with their checked list. -/

namespace Jones.FourteenCrossing.Five3632

open ThirteenCrossing

private def filterSlices : List (List (List Nat)) := [
  (orders.drop 0).take 45,
  (orders.drop 45).take 45,
  (orders.drop 90).take 45,
  (orders.drop 135).take 45,
  (orders.drop 180).take 45,
  (orders.drop 225).take 45,
  (orders.drop 270).take 45,
  (orders.drop 315).take 45,
  (orders.drop 360).take 45,
  (orders.drop 405).take 45,
  (orders.drop 450).take 45,
  (orders.drop 495).take 45,
  (orders.drop 540).take 45,
  (orders.drop 585).take 8]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    orders.filter (fun r => !(cyclicExclusions 4).contains r) = remainingOrders := by
  have partition : filterSlices.flatten = orders := by decide +kernel
  have filtered : filterSlices.map (fun rows => rows.filter (fun r => !(cyclicExclusions 4).contains r)) = [
      (remainingOrders.drop 0).take 27,
      (remainingOrders.drop 27).take 24,
      (remainingOrders.drop 51).take 32,
      (remainingOrders.drop 83).take 28,
      (remainingOrders.drop 111).take 28,
      (remainingOrders.drop 139).take 32,
      (remainingOrders.drop 171).take 30,
      (remainingOrders.drop 201).take 25,
      (remainingOrders.drop 226).take 26,
      (remainingOrders.drop 252).take 24,
      (remainingOrders.drop 276).take 29,
      (remainingOrders.drop 305).take 27,
      (remainingOrders.drop 332).take 24,
      (remainingOrders.drop 356).take 6] := by
    simp only [filterSlices, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨filterCheck0, filterCheck45, filterCheck90, filterCheck135, filterCheck180, filterCheck225,
      filterCheck270, filterCheck315, filterCheck360, filterCheck405, filterCheck450, filterCheck495,
      filterCheck540, filterCheck585⟩
  rw [← partition, List.filter_flatten, filtered]
  decide +kernel

end Jones.FourteenCrossing.Five3632
