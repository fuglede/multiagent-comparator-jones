import Proofs.FourteenCrossingProfiles.Five3362FilterCheck0
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck40
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck80
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck120
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck160
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck200
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck240
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck280
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck320
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck360
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck400
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck440
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck480
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck520
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck560
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck600
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck640
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck680
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck720
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck760
import Proofs.FourteenCrossingProfiles.Five3362FilterCheck800

/-! Equality of the retained unsigned orders with their checked list. -/

namespace Jones.FourteenCrossing.Five3362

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
  (orders.drop 360).take 40,
  (orders.drop 400).take 40,
  (orders.drop 440).take 40,
  (orders.drop 480).take 40,
  (orders.drop 520).take 40,
  (orders.drop 560).take 40,
  (orders.drop 600).take 40,
  (orders.drop 640).take 40,
  (orders.drop 680).take 40,
  (orders.drop 720).take 40,
  (orders.drop 760).take 40,
  (orders.drop 800).take 13]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem remainingOrders_eq :
    orders.filter (fun r => !exclusions.contains r) = remainingOrders := by
  have partition : filterSlices.flatten = orders := by decide +kernel
  have filtered : filterSlices.map (fun rows => rows.filter (fun r => !exclusions.contains r)) = [
      (remainingOrders.drop 0).take 17,
      (remainingOrders.drop 17).take 20,
      (remainingOrders.drop 37).take 14,
      (remainingOrders.drop 51).take 17,
      (remainingOrders.drop 68).take 18,
      (remainingOrders.drop 86).take 17,
      (remainingOrders.drop 103).take 17,
      (remainingOrders.drop 120).take 17,
      (remainingOrders.drop 137).take 30,
      (remainingOrders.drop 167).take 30,
      (remainingOrders.drop 197).take 18,
      (remainingOrders.drop 215).take 13,
      (remainingOrders.drop 228).take 16,
      (remainingOrders.drop 244).take 14,
      (remainingOrders.drop 258).take 14,
      (remainingOrders.drop 272).take 13,
      (remainingOrders.drop 285).take 19,
      (remainingOrders.drop 304).take 14,
      (remainingOrders.drop 318).take 24,
      (remainingOrders.drop 342).take 24,
      (remainingOrders.drop 366).take 10] := by
    simp only [filterSlices, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨filterCheck0, filterCheck40, filterCheck80, filterCheck120, filterCheck160, filterCheck200,
      filterCheck240, filterCheck280, filterCheck320, filterCheck360, filterCheck400, filterCheck440,
      filterCheck480, filterCheck520, filterCheck560, filterCheck600, filterCheck640, filterCheck680,
      filterCheck720, filterCheck760, filterCheck800⟩
  rw [← partition, List.filter_flatten, filtered]
  decide +kernel

end Jones.FourteenCrossing.Five3362
