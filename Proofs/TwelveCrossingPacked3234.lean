import Proofs.PackedTwelveProfileCertificate

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

private def profile3234 : List Nat := [3, 2, 3, 4]

private def entries3234 : List Entry := [
  ([0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 3, 2], [⟨3, 1, 1, 1, 9⟩, ⟨6, 0, 0, 1, 6⟩, ⟨10, 0, 0, 4, 3⟩], []),
  ([0, 0, 1, 0, 3, 2, 3, 2, 1, 3, 2, 3], [⟨3, 1, 1, 1, 9⟩, ⟨6, 0, 0, 1, 6⟩, ⟨9, 0, 0, 0, 3⟩], []),
  ([0, 0, 1, 0, 2, 3, 2, 1, 3, 3, 2, 3], [⟨5, 0, 0, 1, 7⟩, ⟨9, 0, 0, 0, 3⟩], []),
  ([0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 3, 3], [⟨5, 0, 0, 1, 7⟩, ⟨8, 0, 0, 0, 4⟩], [(281241747145, 2058), (281241747955, 2059), (281246530843, 2266)]),
  ([0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 2, 3], [⟨3, 1, 1, 2, 9⟩, ⟨7, 0, 0, 0, 5⟩, ⟨9, 0, 0, 0, 3⟩], []),
  ([0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3], [⟨6, 0, 0, 0, 6⟩, ⟨8, 0, 0, 0, 4⟩], []),
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orders3234 : ordersFor profile3234 = entries3234.map Prod.fst := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem hints3234 : entries3234.all hintsChecked = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coverage3234 : entries3234.all coverageChecked = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem replays3234 : entries3234.all replayWordsChecked = true := by
  decide +kernel

/-- All orders with multiplicities `[3, 2, 3, 4]` have checked certificates. -/
theorem certify3234 (r : List Nat) (listed : r ∈ ordersFor [3, 2, 3, 4]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders3234 hints3234 coverage3234 replays3234 r listed

end Jones.TwelveCrossing.PackedProfiles
