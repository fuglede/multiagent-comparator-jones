import Proofs.TwelveCrossingPacked2343.Orders
import Proofs.TwelveCrossingPacked2343.Metadata
import Proofs.TwelveCrossingPacked2343.Signed1
import Proofs.TwelveCrossingPacked2343.Signed2

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P2343

private theorem coverage2343 : entries2343.all coverageChecked = true := by
  simp only [entries2343, List.map_append, List.all_append,
    coverage2343Batch0, coverage2343Batch1, Bool.true_and]

/-- Every order with multiplicities `[2, 3, 4, 3]` has a checked certificate. -/
theorem certify2343 (r : List Nat) (listed : r ∈ ordersFor [2, 3, 4, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders2343 hints2343 coverage2343 replayWords2343 r listed

end Jones.TwelveCrossing.PackedProfiles
