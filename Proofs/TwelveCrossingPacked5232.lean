import Proofs.TwelveCrossingPacked5232.Orders
import Proofs.TwelveCrossingPacked5232.Metadata
import Proofs.TwelveCrossingPacked5232.Signed1
import Proofs.TwelveCrossingPacked5232.Signed2
import Proofs.TwelveCrossingPacked5232.Signed3
import Proofs.TwelveCrossingPacked5232.Signed4
import Proofs.TwelveCrossingPacked5232.Signed5
import Proofs.TwelveCrossingPacked5232.Signed6
import Proofs.TwelveCrossingPacked5232.Signed7

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P5232

private theorem coverage5232 : entries5232.all coverageChecked = true := by
  simp only [entries5232, List.map_append, List.all_append,
    coverage5232Batch0, coverage5232Batch1, coverage5232Batch2, coverage5232Batch3,
    coverage5232Batch4, coverage5232Batch5, coverage5232Batch6, Bool.true_and]

/-- Every order with multiplicities `[5, 2, 3, 2]` has a checked certificate. -/
theorem certify5232 (r : List Nat) (listed : r ∈ ordersFor [5, 2, 3, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders5232 hints5232 coverage5232 replayWords5232 r listed

end Jones.TwelveCrossing.PackedProfiles
