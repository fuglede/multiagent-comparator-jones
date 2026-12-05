import Proofs.TwelveCrossingPacked5223.Orders
import Proofs.TwelveCrossingPacked5223.Metadata
import Proofs.TwelveCrossingPacked5223.Signed1
import Proofs.TwelveCrossingPacked5223.Signed2
import Proofs.TwelveCrossingPacked5223.Signed3
import Proofs.TwelveCrossingPacked5223.Signed4
import Proofs.TwelveCrossingPacked5223.Signed5

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P5223

private theorem coverage5223 : entries5223.all coverageChecked = true := by
  simp only [entries5223, List.map_append, List.all_append,
    coverage5223Batch0, coverage5223Batch1, coverage5223Batch2, coverage5223Batch3, coverage5223Batch4, Bool.true_and]

/-- Every order with multiplicities `[5, 2, 2, 3]` has a checked certificate. -/
theorem certify5223 (r : List Nat) (listed : r ∈ ordersFor [5, 2, 2, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders5223 hints5223 coverage5223 replayWords5223 r listed

end Jones.TwelveCrossing.PackedProfiles
