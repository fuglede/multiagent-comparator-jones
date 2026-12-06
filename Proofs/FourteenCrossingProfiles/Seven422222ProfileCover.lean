import Proofs.FourteenCrossingProfileBatches
import Proofs.FourteenCrossingProfiles.Seven422222OrderCover

/-! All eight orders of this profile can use the same signed certificate. -/

namespace Jones.FourteenCrossing.Seven422222

open AdjacentProjection ThirteenCrossing

private def routes : List (List Nat × List Nat) := [
  (Seven422222Order.order, []),
  ([0,0,0,1,0,4,3,2,1,5,4,3,2,5], [4]),
  ([0,0,0,1,0,3,2,1,5,4,3,2,5,4], [4,4]),
  ([0,0,0,1,0,3,2,1,4,3,2,5,4,5], [7,4,4]),
  ([0,0,0,1,0,2,1,5,4,3,2,5,4,3], [4,4,4]),
  ([0,0,0,1,0,2,1,4,3,2,5,4,3,5], [6,4,4,4]),
  ([0,0,0,1,0,2,1,3,2,5,4,3,5,4], [6,6,4,4,4]),
  ([0,0,0,1,0,2,1,3,2,4,3,5,4,5], [8,6,6,4,4,4])]

private theorem orders_eq : ordersFor 6 [4,2,2,2,2,2] = routes.map Prod.fst := by
  rw [ordersFor_eq_maximalRunSeeds 6 2 _ (by decide) (by decide)]
  decide +kernel

private theorem routes_checked : routes.all (fun (r, edits) =>
    (r.all (fun i => decide (i < 6)) && decide (r.length ≤ 14)) &&
      replayHeadCycles (edits.map HeadCycle.insert) r == some Seven422222Order.order) = true := by
  decide +kernel

/-- Every knot with unit Jones coefficients in this packed profile is an unknot. -/
theorem covered (hints : List Nat → List LoweringHint) :
    PackedOrdersCovered 6 (ordersFor 6 [4,2,2,2,2,2]) hints := by
  intro r listed w eligible knot unit
  rw [orders_eq] at listed
  obtain ⟨⟨source,edits⟩,route,rfl⟩ := List.mem_map.mp listed
  obtain ⟨bounds,accepted⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp routes_checked _ route)
  obtain ⟨bounded,length⟩ := Bool.and_eq_true_iff.mp bounds
  have bound : ∀ i ∈ source, i < 6 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)
  rcases transport_packedSigning (.inr rfl) bound (of_decide_eq_true length)
      (beq_iff_eq.mp accepted) eligible knot unit with done | ⟨v,signing,vKnot,vUnit,move⟩
  · exact done
  · exact move.trans (Seven422222Order.detects signing vKnot vUnit)

end Jones.FourteenCrossing.Seven422222
