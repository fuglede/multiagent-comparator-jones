import Proofs.TwelveCrossingPacked2622.Orders
import Proofs.TwelveCrossingPacked2622.Metadata
import Proofs.TwelveCrossingPacked2622.Signed1
import Proofs.TwelveCrossingPacked2622.Signed2
import Proofs.TwelveCrossingPacked2622.Signed3
import Proofs.TwelveCrossingPacked2622.Signed4
import Proofs.TwelveCrossingPacked2622.Signed5
import Proofs.TwelveCrossingPacked2622.Signed6
import Proofs.TwelveCrossingPacked2622.Signed7

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P2622

private theorem coverage2622 : entries2622.all coverageChecked = true := by
  simp only [entries2622, List.map_append, List.all_append,
    coverage2622Batch0, coverage2622Batch1, coverage2622Batch2, coverage2622Batch3, coverage2622Batch4, coverage2622Batch5, coverage2622Batch6, Bool.true_and]

/-- Every order with multiplicities `[2, 6, 2, 2]` has a checked certificate. -/
theorem certify2622 (r : List Nat) (listed : r ∈ ordersFor [2, 6, 2, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders2622 hints2622 coverage2622 replayWords2622 r listed

end Jones.TwelveCrossing.PackedProfiles
