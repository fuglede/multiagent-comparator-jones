import Proofs.BraidMarkovReplay
import Proofs.TwelveCrossingSignedCover

/-! A checked sample of six orders in the twelve-crossing signed cover. -/

namespace Jones.TwelveCrossing.Sample

open AdjacentProjection

/-- Six unsigned orders and their supplied lowering hints. -/
def entries : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 0, 3, 2, 1, 3, 2, 1, 0, 1],
    [⟨0, 4, 4, 5, 0⟩, ⟨1, 3, 3, 4, 11⟩, ⟨2, 2, 2, 3, 10⟩, ⟨3, 1, 1, 2, 9⟩,
      ⟨4, 0, 0, 1, 8⟩, ⟨7, 0, 0, 7, 6⟩, ⟨9, 0, 0, 0, 2⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 1, 3, 2],
    [⟨5, 1, 1, 3, 7⟩, ⟨6, 0, 0, 2, 6⟩, ⟨10, 0, 0, 6, 3⟩]),
  ([0, 0, 0, 3, 2, 1, 0, 0, 3, 3, 2, 1],
    [⟨0, 3, 3, 6, 0⟩, ⟨1, 2, 2, 5, 11⟩, ⟨2, 1, 1, 4, 10⟩,
      ⟨3, 0, 0, 3, 9⟩, ⟨9, 0, 0, 4, 4⟩]),
  ([0, 0, 0, 3, 2, 1, 1, 1, 0, 3, 2, 1],
    [⟨0, 3, 3, 7, 0⟩, ⟨1, 2, 2, 6, 11⟩, ⟨2, 1, 1, 5, 10⟩,
      ⟨3, 0, 0, 4, 9⟩, ⟨8, 1, 1, 5, 5⟩, ⟨9, 0, 0, 4, 4⟩]),
  ([0, 0, 1, 0, 2, 1, 0, 1, 1, 3, 2, 3],
    [⟨5, 0, 0, 0, 6⟩, ⟨9, 0, 0, 0, 3⟩]),
  ([0, 0, 2, 1, 0, 3, 2, 1, 0, 1, 2, 3],
    [⟨7, 0, 0, 0, 2⟩, ⟨10, 0, 0, 2, 2⟩, ⟨11, 0, 2, 4, 2⟩])
]

private def survivor : BraidWord 4 := [⟨0, .positive⟩, ⟨0, .positive⟩, ⟨1, .negative⟩, ⟨0, .negative⟩,
  ⟨2, .negative⟩, ⟨1, .negative⟩, ⟨0, .positive⟩, ⟨1, .negative⟩, ⟨1, .negative⟩,
  ⟨3, .positive⟩, ⟨2, .negative⟩, ⟨3, .positive⟩]

private def edits : List BraidMarkovReplay.Edit := [.fixed 4 [.cycle 3, .exposeCycle 1, .cycle 11],
  .fixed 4 [.cycle 1, .cycle 2, .insert 0 .positive, .cycle 12, .braid 0 0 0],
  .fixed 4 [.cycle 3, .cancel 0 0],
  .fixed 4 [.cycle 6, .insert 1 .negative],
  .fixed 4 [.cycle 13, .insert 1 .negative],
  .fixed 4 [
    .cycle 1, .cycle 16, .insert 1 .positive, .cycle 2, .cycle 17,
    .cycle 7, .insert 1 .positive, .cycle 13, .cycle 10, .insert 1 .positive,
    .cycle 12, .cycle 15, .insert 1 .positive, .cycle 9, .cancel 0 0,
    .cycle 1, .cancel 0 0, .cycle 19, .cycle 2, .cancel 0 0,
    .cycle 16, .cycle 5, .cancel 0 0, .cycle 11, .cycle 6,
    .cancel 0 0, .cycle 8],
  .flype 0 2 5 true,
  .fixed 4 [
    .cycle 1, .insert 1 .negative, .cycle 15, .insert 1 .negative, .cycle 10,
    .insert 1 .negative, .cycle 10, .cycle 9, .insert 1 .negative, .cycle 13,
    .cycle 8, .insert 1 .negative, .cycle 16, .cycle 4, .cancel 0 0,
    .cycle 18, .cycle 5, .cancel 0 0, .cycle 15, .cycle 11,
    .cancel 0 0, .cycle 7, .cycle 1, .cycle 16, .cancel 0 0],
  .fixed 4 [
    .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 15, .cycle 14,
    .cycle 4, .insert 1 .positive, .cycle 14, .cycle 5, .insert 0 .positive,
    .cycle 15, .cycle 3, .braid 0 0 0, .cycle 17, .cycle 1,
    .braid 0 0 0, .cycle 19, .cycle 3, .exposeCycle 1, .cycle 19,
    .cycle 17, .exposeCycle 1, .cycle 19, .cycle 1, .braid 0 0 0,
    .cycle 19],
  .fixed 4 [
    .cycle 5, .cycle 2, .cancel 0 0, .cycle 16, .cycle 1,
    .cancel 0 0, .cycle 15, .cancel 0 0],
  .fixed 4 [
    .cycle 9, .cycle 1, .braid 0 0 0, .cycle 13, .cycle 3,
    .exposeCycle 1, .cycle 13, .cycle 11, .cycle 4, .braid 0 0 0,
    .cycle 10, .cycle 6, .cancel 0 0, .cycle 6, .cycle 2,
    .braid 0 0 0, .cycle 10, .cycle 4, .exposeCycle 1, .cycle 11,
    .cycle 8, .cycle 1, .exposeCycle 1, .cycle 11, .cycle 11,
    .cycle 2, .braid 0 0 0, .cycle 10],
  .trim 3 true,
  .fixed 3 [
    .cycle 2, .cycle 8, .cancel 0 0, .cycle 1, .cycle 7,
    .cancel 0 0],
  .fixed 3 [.cycle 1, .exposeCycle 1, .cycle 6],
  .fixed 3 [.cycle 1, .insert 1 .negative],
  .fixed 3 [
    .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 8,
    .cycle 7, .cycle 4, .insert 1 .positive, .cycle 7, .cycle 5,
    .insert 0 .positive, .cycle 8, .cycle 3, .braid 0 0 0, .cycle 10,
    .cycle 1, .braid 0 0 0, .cycle 12, .cycle 3, .exposeCycle 1,
    .cycle 12, .cycle 10, .exposeCycle 1, .cycle 12, .cycle 1,
    .braid 0 0 0, .cycle 12],
  .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 9],
  .fixed 3 [.cycle 1, .cancel 0 0],
  .fixed 3 [.cycle 1, .cycle 2, .insert 2 .negative, .cycle 9],
  .fixed 3 [
    .cycle 11, .insert 2 .positive, .cycle 2, .cycle 12, .insert 1 .positive,
    .cycle 3, .cycle 13, .insert 0 .positive, .cycle 4, .cycle 14,
    .cycle 13, .exposeCycle 1, .cycle 16, .cycle 4, .cycle 14,
    .braid 0 0 0, .cycle 3, .cycle 12, .exposeCycle 1, .cycle 16,
    .cycle 5, .cycle 13, .braid 0 0 0, .cycle 4, .cycle 11,
    .cancel 0 0, .cycle 4, .cycle 10, .cancel 0 0, .cycle 3,
    .cycle 10, .insert 2 .positive, .cycle 5, .cycle 11, .insert 1 .positive,
    .cycle 6, .cycle 9, .exposeCycle 1, .cycle 16, .cycle 8,
    .cycle 7, .braid 0 0 0, .cycle 10, .cycle 9, .braid 0 0 0,
    .cycle 8, .cycle 8, .exposeCycle 1, .cycle 16, .cycle 9,
    .cycle 5, .cancel 0 0, .cycle 10, .cycle 4, .cancel 0 0,
    .cycle 9, .cycle 5, .insert 1 .positive, .cycle 10, .cycle 6,
    .insert 0 .positive, .cycle 11, .cycle 4, .braid 0 0 0, .cycle 13,
    .cycle 2, .cancel 0 0, .cycle 13, .cycle 1, .cancel 0 0,
    .cycle 12, .cancel 0 0, .cycle 3, .cycle 1, .braid 0 0 0,
    .cycle 10, .exposeCycle 1, .cycle 10, .cycle 3, .exposeCycle 1,
    .cycle 10, .cycle 8, .cycle 1, .braid 0 0 0, .cycle 10,
    .cycle 5, .insert 1 .positive, .cycle 8, .cycle 3, .braid 0 0 0,
    .cycle 10, .cycle 2, .exposeCycle 1, .cycle 12, .cycle 11,
    .braid 0 0 0, .cycle 4],
  .trim 12 false,
  .fixed 2 [
    .cycle 3, .cycle 8, .cancel 0 0, .cycle 2, .cycle 7,
    .cancel 0 0, .cycle 1, .cycle 6, .cancel 0 0, .cycle 6,
    .insert 1 .positive, .cycle 2, .cycle 7, .insert 0 .positive, .cycle 3,
    .cycle 8, .cycle 7, .cancel 0 0, .cycle 1, .cycle 6,
    .cancel 0 0, .cycle 6, .insert 0 .positive, .cycle 2, .cycle 4,
    .cancel 0 0, .cycle 2, .cycle 5, .insert 1 .positive, .cycle 3,
    .cycle 6, .insert 0 .positive, .cycle 4, .cycle 4, .braid 0 0 0,
    .cycle 6, .cycle 3, .cancel 0 0, .cycle 5, .cycle 4,
    .insert 1 .positive, .cycle 6, .cycle 5, .insert 0 .positive, .cycle 7,
    .cycle 3, .braid 0 0 0, .cycle 9, .cycle 2, .braid 0 0 0,
    .cycle 10, .cycle 1, .cancel 0 0, .cycle 9, .cancel 0 0,
    .cycle 8, .insert 1 .positive, .cycle 2, .cycle 9, .insert 0 .positive,
    .cycle 3, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3,
    .cycle 8, .cancel 0 0, .cycle 2, .cycle 7, .cancel 0 0,
    .cycle 1, .cycle 7, .insert 0 .positive, .cycle 3, .cycle 5,
    .cancel 0 0, .cycle 3, .cycle 4, .cancel 0 0, .cycle 2,
    .cycle 4, .insert 0 .positive, .cycle 4, .cycle 5, .insert 1 .positive,
    .cycle 5, .cycle 3, .braid 0 0 0, .cycle 7, .cycle 1,
    .cancel 0 0, .cycle 7, .cancel 0 0],
  .fixed 2 [.cycle 4, .insert 1 .negative],
  .fixed 2 [
    .cycle 1, .cycle 2, .cancel 0 0, .cycle 4, .cycle 1,
    .cancel 0 0, .cycle 3, .cancel 0 0],
  .trim 0 true,
  .trim 0 true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The survivor shortens via Artin moves, a flype, and destabilizations. -/
theorem survivor_unknot : IsUnknot ⟨4, survivor⟩ :=
  BraidMarkovReplay.checkUnknot_sound (edits := edits) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem valid_hints :
    entries.all (fun (r, h) => h.all (checkLoweringHint (decodeIndices 4 r))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem candidates_eq :
    entries.flatMap (fun (r, h) => candidatesWithHints r h) = [survivor] := by
  decide +kernel

/-- Each signing retained by the six-order sample is an unknot. -/
theorem candidates_unknot (w : BraidWord 4)
    (member : w ∈ entries.flatMap (fun (r, h) => candidatesWithHints r h)) :
    IsUnknot ⟨4, w⟩ := by
  rw [candidates_eq, List.mem_singleton] at member
  subst w
  exact survivor_unknot

/-- Each listed unsigned order has a certificate for the twelve-crossing cover. -/
theorem certify_order (r : List Nat) (covered : r ∈ entries.map Prod.fst) :
    ∃ hints : List LoweringHint,
      hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
      ∀ w ∈ candidatesWithHints r hints, IsUnknot ⟨4,w⟩ := by
  obtain ⟨⟨order, hints⟩, member, rfl⟩ := List.mem_map.mp covered
  refine ⟨hints, List.all_eq_true.mp valid_hints _ member, ?_⟩
  intro w retained
  exact candidates_unknot w (List.mem_flatMap.mpr ⟨(order, hints), member, retained⟩)

end Jones.TwelveCrossing.Sample
