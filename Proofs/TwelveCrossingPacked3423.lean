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

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3423

private theorem coverage3423 : entries3423.all coverageChecked = true := by
  simp only [entries3423, List.map_append, List.all_append,
    coverage3423Batch0, coverage3423Batch1, coverage3423Batch2, coverage3423Batch3,
    coverage3423Batch4, coverage3423Batch5, coverage3423Batch6, coverage3423Batch7,
    coverage3423Batch8, Bool.true_and]

/-- Every order with multiplicities `[3, 4, 2, 3]` has a checked certificate. -/
theorem certify3423 (r : List Nat) (listed : r ∈ ordersFor [3, 4, 2, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders3423 hints3423 coverage3423 replayWords3423 r listed

end Jones.TwelveCrossing.PackedProfiles
