import Proofs.TwelveCrossingSignedCover
import Proofs.BraidMarkovReplay

/-! A projection batch of the twelve-crossing profile with multiplicities `[2, 4, 3, 3]`. -/

namespace Jones.TwelveCrossing.TwoFourThreeThree

open AdjacentProjection

private def profile : List Nat := [2, 4, 3, 3]

private def entries : List (List Nat × List LoweringHint) := [
  ([0, 1, 0, 1, 3, 2, 1, 3, 2, 1, 3, 2],
    [⟨1, 0, 0, 0, 9⟩, ⟨4, 0, 0, 1, 8⟩, ⟨7, 0, 0, 1, 5⟩, ⟨10, 0, 0, 4, 3⟩]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 2, 3],
    [⟨1, 0, 0, 0, 8⟩, ⟨6, 0, 0, 1, 6⟩, ⟨9, 0, 0, 0, 3⟩])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem batch_orders :
    ordersForFirstTwoTraces profile [false, true, false, true, true, true]
      [false, false, true, false, true, false, true] =
      entries.map Prod.fst := by
  decide +kernel

private def survivor : BraidWord 4 :=
  [⟨0, .positive⟩, ⟨1, .positive⟩, ⟨0, .negative⟩, ⟨1, .positive⟩,
   ⟨2, .positive⟩, ⟨1, .positive⟩, ⟨3, .positive⟩, ⟨2, .negative⟩,
   ⟨1, .negative⟩, ⟨3, .positive⟩, ⟨2, .negative⟩, ⟨3, .positive⟩]

private def edits : List BraidMarkovReplay.Edit := [.fixed 4 [.cycle 1, .cycle 2, .insert 1 .negative, .cycle 12],
  .fixed 4 [.cycle 13, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 10],
  .trim 1 true,
  .fixed 3 [.cycle 10, .cancel 0 0],
  .fixed 3 [.cycle 1, .cycle 2, .insert 1 .negative, .cycle 9],
  .fixed 3 [.cycle 8, .cycle 2, .insert 1 .positive, .cycle 11, .braid 0 0 0],
  .fixed 3 [.cycle 3, .cycle 2, .insert 1 .positive, .cycle 13, .braid 0 0 0],
  .fixed 3 [.cycle 1, .cycle 2, .cancel 0 0, .cycle 11, .cycle 1, .cancel 0 0, .cycle 10, .cancel 0 0],
  .fixed 3 [.cycle 3, .exposeCycle 1, .cycle 8],
  .fixed 3 [.cycle 1, .exposeCycle 1, .cycle 8, .cycle 4, .insert 0 .positive, .cycle 7,
    .cycle 3, .exposeCycle 1, .cycle 10, .cycle 8, .cycle 1, .braid 0 0 0, .cycle 10],
  .fixed 3 [.cycle 5, .cancel 0 0],
  .trim 6 true,
  .fixed 2 [.cycle 2, .cycle 5, .cancel 0 0, .cycle 1, .cycle 4, .cancel 0 0],
  .fixed 2 [.cycle 2, .cycle 2, .insert 0 .positive, .cycle 4, .braid 0 0 0],
  .fixed 2 [.cycle 3, .cancel 0 0],
  .trim 2 true,
  .fixed 1 [.cycle 1, .cycle 1, .cancel 0 0],
  .trim 0 true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem survivor_unknot : IsUnknot ⟨4, survivor⟩ :=
  BraidMarkovReplay.checkUnknot_sound (edits := edits) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem hints_valid :
    entries.all (fun (r, h) => h.all (checkLoweringHint (decodeIndices 4 r))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem candidates_eq :
    entries.flatMap (fun (r, h) => candidatesWithHints r h) = [survivor] := by
  decide +kernel

/-- All signings retained by this projection batch have checked unknot replays. -/
theorem certify_order (r : List Nat)
    (listed : r ∈ ordersForFirstTwoTraces [2, 4, 3, 3] [false, true, false, true, true, true]
      [false, false, true, false, true, false, true]) :
    ∃ hints : List LoweringHint,
      hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r hints, IsUnknot ⟨4, w⟩ := by
  change r ∈ ordersForFirstTwoTraces profile _ _ at listed
  rw [batch_orders] at listed
  obtain ⟨⟨order, hints⟩, member, rfl⟩ := List.mem_map.mp listed
  refine ⟨hints, List.all_eq_true.mp hints_valid _ member, ?_⟩
  intro w retained
  have candidate : w ∈ entries.flatMap (fun (r, h) => candidatesWithHints r h) :=
    List.mem_flatMap.mpr ⟨(order, hints), member, retained⟩
  rw [candidates_eq, List.mem_singleton] at candidate
  subst w
  exact survivor_unknot

end Jones.TwelveCrossing.TwoFourThreeThree
