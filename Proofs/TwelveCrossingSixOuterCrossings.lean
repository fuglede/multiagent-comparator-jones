import Proofs.TwelveCrossingSignedCover

/-! Certificates for the twelve-crossing profiles with six occurrences of
an outer generator and two occurrences of each other generator. -/

namespace Jones.TwelveCrossing.SixOuterCrossings

open AdjacentProjection

private def entries : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 2, 1],
    [⟨0, 3, 3, 7, 0⟩, ⟨1, 2, 2, 6, 6⟩, ⟨2, 1, 1, 5, 5⟩, ⟨3, 0, 0, 4, 4⟩,
      ⟨6, 3, 3, 7, 0⟩, ⟨7, 2, 2, 6, 6⟩, ⟨8, 1, 1, 5, 5⟩, ⟨9, 0, 0, 4, 4⟩]),
  ([0, 0, 0, 2, 1, 0, 0, 0, 3, 2, 1, 3],
    [⟨5, 3, 3, 4, 2⟩, ⟨6, 2, 2, 3, 6⟩, ⟨7, 1, 1, 2, 5⟩, ⟨8, 0, 0, 1, 4⟩,
      ⟨11, 0, 3, 7, 2⟩]),
  ([0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 3, 2],
    [⟨4, 3, 3, 4, 3⟩, ⟨5, 2, 2, 3, 7⟩, ⟨6, 1, 1, 2, 6⟩, ⟨7, 0, 0, 1, 5⟩,
      ⟨10, 0, 0, 7, 3⟩]),
  ([0, 0, 0, 1, 0, 0, 0, 2, 1, 3, 2, 3],
    [⟨9, 0, 0, 0, 3⟩]),
  ([0, 0, 0, 0, 0, 3, 2, 1, 0, 3, 2, 1],
    [⟨0, 5, 5, 7, 0⟩, ⟨1, 4, 4, 6, 11⟩, ⟨2, 3, 3, 5, 10⟩, ⟨3, 2, 2, 4, 9⟩,
      ⟨4, 1, 1, 3, 8⟩, ⟨5, 0, 0, 2, 7⟩, ⟨8, 1, 1, 7, 5⟩, ⟨9, 0, 0, 6, 4⟩]),
  ([0, 0, 0, 0, 0, 2, 1, 0, 3, 2, 1, 3],
    [⟨7, 1, 1, 2, 5⟩, ⟨8, 0, 0, 1, 4⟩, ⟨11, 0, 5, 7, 2⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2],
    [⟨6, 1, 1, 2, 6⟩, ⟨7, 0, 0, 1, 5⟩, ⟨10, 0, 0, 7, 3⟩]),
  ([0, 0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3],
    [⟨9, 0, 0, 0, 3⟩])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem left_orders : ordersFor [6, 2, 2, 2] = entries.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem right_orders : ordersFor [2, 2, 2, 6] = [] := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem hints_valid :
    entries.all (fun (r, h) => h.all (checkLoweringHint (decodeIndices 4 r))) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem no_candidates :
    entries.flatMap (fun (r, h) => candidatesWithHints r h) = [] := by
  decide +kernel

/-- Neither profile with six crossings on an outer generator contributes
a candidate to the twelve-crossing cover. -/
theorem certify_order (r : List Nat)
    (listed : r ∈ ordersFor [6, 2, 2, 2] ∨ r ∈ ordersFor [2, 2, 2, 6]) :
    ∃ hints : List LoweringHint,
      hints.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        candidatesWithHints r hints = [] := by
  rw [left_orders, right_orders] at listed
  rcases listed with left | right
  · obtain ⟨⟨order, hints⟩, member, rfl⟩ := List.mem_map.mp left
    exact ⟨hints, List.all_eq_true.mp hints_valid _ member,
      List.flatMap_eq_nil_iff.mp no_candidates _ member⟩
  · exact False.elim (List.not_mem_nil right)

end Jones.TwelveCrossing.SixOuterCrossings
