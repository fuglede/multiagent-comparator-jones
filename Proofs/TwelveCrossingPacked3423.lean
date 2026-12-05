import Proofs.TwelveCrossingPacked3423.Orders
import Proofs.TwelveCrossingPacked3423.Metadata
import Proofs.TwelveCrossingPacked3423.Signed1
import Proofs.TwelveCrossingPacked3423.Signed2
import Proofs.TwelveCrossingPacked3423.Signed3
import Proofs.TwelveCrossingPacked3423.Signed4
import Proofs.TwelveCrossingPacked3423.Signed5
import Proofs.TwelveCrossingPacked3423.Signed6
import Proofs.TwelveCrossingPacked3423.Signed7
import Proofs.TwelveCrossingPacked3423.Signed8
import Proofs.TwelveCrossingPacked3423.Signed9

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P3423

private theorem coverage3423 : signedCover entries3423 := by
  simp only [entries3423, List.map_append, signedCover_append_iff,
    coverage3423Batch0, coverage3423Batch1, coverage3423Batch2, coverage3423Batch3, coverage3423Batch4, coverage3423Batch5, coverage3423Batch6, coverage3423Batch7, coverage3423Batch8, and_true]

/-- Every order with multiplicities `[3, 4, 2, 3]` has a checked certificate. -/
theorem certify3423 (r : List Nat) (listed : r ∈ ordersFor [3, 4, 2, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile_of_signedCover orders3423 hints3423 coverage3423 replayWords3423 r listed

end Jones.TwelveCrossing.PackedProfiles
