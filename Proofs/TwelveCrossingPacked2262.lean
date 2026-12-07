import Proofs.TwelveCrossingPacked2262.Orders
import Proofs.TwelveCrossingPacked2262.Metadata
import Proofs.TwelveCrossingPacked2262.Signed1
import Proofs.TwelveCrossingPacked2262.Signed2
import Proofs.TwelveCrossingPacked2262.Signed3
import Proofs.TwelveCrossingPacked2262.Signed4
import Proofs.TwelveCrossingPacked2262.Signed5
import Proofs.TwelveCrossingPacked2262.Signed6
import Proofs.TwelveCrossingPacked2262.Signed7
import Proofs.TwelveCrossingPacked2262.Signed8

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P2262

private theorem coverage2262 : signedCover entries2262 := by
  simp only [entries2262, List.map_append, signedCover_append_iff,
    coverage2262Batch0, coverage2262Batch1, coverage2262Batch2, coverage2262Batch3, coverage2262Batch4, coverage2262Batch5, coverage2262Batch6, coverage2262Batch7, and_true]

/-- Every order with multiplicities `[2, 2, 6, 2]` has a checked certificate. -/
theorem certify2262 (r : List Nat) (listed : r ∈ ordersFor [2, 2, 6, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile_of_signedCover orders2262 hints2262 coverage2262 replayWords2262 r listed

end Jones.TwelveCrossing.PackedProfiles
