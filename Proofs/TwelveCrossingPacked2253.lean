import Proofs.TwelveCrossingPacked2253.Orders
import Proofs.TwelveCrossingPacked2253.Metadata
import Proofs.TwelveCrossingPacked2253.Signed1
import Proofs.TwelveCrossingPacked2253.Signed2
import Proofs.TwelveCrossingPacked2253.Signed3

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P2253

private theorem coverage2253 : entries2253.all coverageChecked = true := by
  simp only [entries2253, List.map_append, List.all_append,
    coverage2253Batch0, coverage2253Batch1, coverage2253Batch2, Bool.true_and]

/-- Every order with multiplicities `[2, 2, 5, 3]` has a checked certificate. -/
theorem certify2253 (r : List Nat) (listed : r ∈ ordersFor [2, 2, 5, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders2253 hints2253 coverage2253 replayWords2253 r listed

end Jones.TwelveCrossing.PackedProfiles
