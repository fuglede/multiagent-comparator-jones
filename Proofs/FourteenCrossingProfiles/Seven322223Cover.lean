import Proofs.FourteenCrossingProfiles.Seven322223ThirdCover
import Proofs.ProjectionSymmetryReplay

/-! Rotations and reflection carry all three representatives to the certified order. -/

namespace Jones.FourteenCrossing.Seven322223

open AdjacentProjection OverlapPartition ThirteenCrossing

private def rotate (w : List Nat) (cut : Nat) : List Nat := w.drop cut ++ w.take cut

private def firstToSecond : List SymmetryMove :=
  let intermediate := normalOrder 6 (rotate second 9)
  [.reflect, .commute (rotate intermediate 2), .rotate 12, .commute (rotate second 9), .rotate 5]

private def secondToThird : List SymmetryMove :=
  let intermediate := normalOrder 6 (rotate second 10)
  [.rotate 10, .commute intermediate, .rotate 2, .commute (third.map (5 - ·)), .reflect]

private def routes : List (List Nat × List SymmetryMove) :=
  [(first,firstToSecond ++ secondToThird), (second,secondToThird), (third,[])]

private theorem routes_eq : routes.map Prod.fst = representatives := rfl

private theorem routes_checked : routes.all (fun (source,steps) =>
    source.all (fun i => decide (i < 6)) && replaySymmetry 6 steps source == some third) = true := by
  decide +kernel

private theorem detects_at_third (w : BraidWord 6) (order : unsigned w = third)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  obtain ⟨v,form,positive,vKnot,vUnit,equiv⟩ := positive_mirror_representative w knot unit
  have indices := form.trans order
  have length : v.length = 14 := by
    simpa only [unsigned,List.length_map,third,List.length_cons,List.length_nil]
      using congrArg List.length indices
  have ends : checkEnds v = true := by
    apply checkEnds_of_outer_counts_ne_two v (by decide)
    · change (v.map Crossing.index).count (0 : Fin 6) ≠ 2
      rw [← count_unsigned v (0 : Fin 6),indices]
      decide +kernel
    · change (v.map Crossing.index).count (5 : Fin 6) ≠ 2
      rw [← count_unsigned v (5 : Fin 6),indices]
      decide +kernel
  rcases detect_shorter_or_signed_without_hints v
      (fun a less => detects_for_word_length_le_thirteen a (by omega))
      vKnot vUnit positive ends with done | signing
  · exact equiv.mpr done
  · rw [indices] at signing
    exact equiv.mpr (Third.detects (mem_signedPackedCandidates_of_unit (.inr rfl) signing vUnit) vKnot vUnit)

private theorem detects_representative {r : List Nat} (listed : r ∈ representatives)
    {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 r [])
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  rw [← routes_eq] at listed
  obtain ⟨⟨source,steps⟩,route,rfl⟩ := List.mem_map.mp listed
  obtain ⟨bounded,accepted⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp routes_checked _ route)
  have bound : ∀ i ∈ source, i < 6 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)
  have input := mem_signedPackedCandidates_inputs (.inr rfl) eligible
  have start : unsigned w = source := by
    have mapped := congrArg (List.map Fin.val) (signedCandidatesWithSlots_indices input)
    simpa only [unsigned,List.map_map,Function.comp_def,val_decodeIndices 6 source bound] using mapped
  have replay : replaySymmetry 6 steps (unsigned w) = some third :=
    start ▸ beq_iff_eq.mp accepted
  obtain ⟨v,order,_,vKnot,vUnit,equiv⟩ := replaySymmetry_sound steps w third replay knot unit
  exact equiv.mpr (detects_at_third v order vKnot vUnit)

/-- Every packed signing in the seven-strand 3, 2, 2, 2, 2, 3 profile is detected. -/
theorem covered (hints : List Nat → List LoweringHint) :
    PackedOrdersCovered 6 (ordersFor 6 [3,2,2,2,2,3]) hints := by
  intro r listed w eligible knot unit
  rcases reduce_to_representatives listed eligible knot unit with done |
    ⟨target,member,v,signed,vKnot,vUnit,move⟩
  · exact done
  · exact move.trans (detects_representative member signed vKnot vUnit)

end Jones.FourteenCrossing.Seven322223
