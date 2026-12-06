import Proofs.PackedTwelveProfileCertificate

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

private def profile4224 : List Nat := [4, 2, 2, 4]

private def entries4224 : List Entry := [
  ([0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 2], [⟨4, 1, 1, 2, 8⟩, ⟨10, 0, 0, 5, 3⟩], []),
  ([0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 3], [⟨6, 0, 0, 1, 6⟩, ⟨9, 0, 0, 0, 3⟩], []),
  ([0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 3], [⟨9, 0, 0, 0, 3⟩], [(271966357765, 553), (271966365055, 554), (271966895767, 2780)]),
  ([0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 3, 3], [⟨4, 1, 1, 2, 8⟩, ⟨8, 0, 0, 0, 4⟩], []),
  ([0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 3], [⟨7, 0, 0, 0, 5⟩], [(282297570805, 726), (282297578095, 727), (282298108807, 2781)]),
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem orders4224 : ordersFor profile4224 = entries4224.map Prod.fst := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem hints4224 : entries4224.all hintsChecked = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem coverage4224 : entries4224.all coverageChecked = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem replays4224 : entries4224.all replayWordsChecked = true := by
  decide +kernel

/-- All orders with multiplicities `[4, 2, 2, 4]` have checked certificates. -/
theorem certify4224 (r : List Nat) (listed : r ∈ ordersFor [4, 2, 2, 4]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders4224 hints4224 coverage4224 replays4224 r listed

end Jones.TwelveCrossing.PackedProfiles
