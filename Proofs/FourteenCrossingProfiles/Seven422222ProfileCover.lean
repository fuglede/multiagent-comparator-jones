import Proofs.FourteenCrossingProfileBatches
import Proofs.FourteenCrossingProfiles.Seven422222OrderCover

/-! All eight orders of this profile can use the same signed certificate. -/

namespace Jones.FourteenCrossing.Seven422222

open AdjacentProjection OverlapPartition SingletonCut ThirteenCrossing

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
    r.all (fun i => decide (i < 6)) && replayUndoCycles edits r == some Seven422222Order.order) = true := by
  decide +kernel

/-- Every knot with unit Jones coefficients in this packed profile is an unknot. -/
theorem covered (hints : List Nat → List LoweringHint) :
    PackedOrdersCovered 6 (ordersFor 6 [4,2,2,2,2,2]) hints := by
  intro r listed w eligible knot unit
  rw [orders_eq] at listed
  obtain ⟨⟨source,edits⟩,route,rfl⟩ := List.mem_map.mp listed
  obtain ⟨bounded,accepted⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp routes_checked _ route)
  have bound : ∀ i ∈ source, i < 6 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)
  have input := mem_signedPackedCandidates_seven_inputs eligible
  have start : unsigned w = source := by
    have mapped := congrArg (List.map Fin.val) (signedCandidatesWithSlots_indices input)
    simpa only [unsigned,List.map_map,Function.comp_def,val_decodeIndices 6 source bound] using mapped
  obtain ⟨v,target,perm,head,move⟩ :=
    replayUndoCycles_sound edits w Seven422222Order.order (by rw [start]; exact beq_iff_eq.mp accepted)
  obtain ⟨positive,ends⟩ := signedCandidatesWithSlots_endChecks input
  have vPositive : firstPositive v = true := by
    have test (u : BraidWord 6) : firstPositive u = u.head?.all (fun c => c.sign == .positive) := by
      cases u <;> rfl
    rwa [test v, head, ← test w]
  have vKnot := isKnot_of_markov move knot
  have vUnit := (jonesCoefficient_markov move).symm.trans unit
  have length : v.length = 14 := by
    simpa only [unsigned,List.length_map,Seven422222Order.order,List.length_cons,List.length_nil]
      using congrArg List.length target
  rcases detect_shorter_or_signed_without_hints v
      (fun a bound => detects_for_word_length_le_thirteen a (by omega))
      vKnot vUnit vPositive ((checkEnds_perm perm).trans ends) with done | signing
  · exact move.trans done
  · rw [target] at signing
    exact move.trans (Seven422222Order.detects (mem_signedPackedCandidates_seven_of_unit signing vUnit) vKnot vUnit)

end Jones.FourteenCrossing.Seven422222
