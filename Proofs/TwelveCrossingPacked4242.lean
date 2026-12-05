import Proofs.TwelveCrossingPacked4242.Orders
import Proofs.TwelveCrossingPacked4242.Metadata
import Proofs.TwelveCrossingPacked4242.Signed1
import Proofs.TwelveCrossingPacked4242.Signed2
import Proofs.TwelveCrossingPacked4242.Signed3
import Proofs.TwelveCrossingPacked4242.Signed4
import Proofs.TwelveCrossingPacked4242.Signed5
import Proofs.TwelveCrossingPacked4242.Signed6
import Proofs.TwelveCrossingPacked4242.Signed7
import Proofs.TwelveCrossingPacked4242.Signed8
import Proofs.TwelveCrossingPacked4242.Signed9
import Proofs.TwelveCrossingPacked4242.Signed10
import Proofs.TwelveCrossingPacked4242.Signed11
import Proofs.TwelveCrossingPacked4242.Signed12

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P4242

private theorem coverage4242 : entries4242.all coverageChecked = true := by
  simp only [entries4242, List.map_append, List.all_append,
    coverage4242Batch0, coverage4242Batch1, coverage4242Batch2, coverage4242Batch3,
    coverage4242Batch4, coverage4242Batch5, coverage4242Batch6, coverage4242Batch7,
    coverage4242Batch8, coverage4242Batch9, coverage4242Batch10, coverage4242Batch11, Bool.true_and]

/-- Every order with multiplicities `[4, 2, 4, 2]` has a checked certificate. -/
theorem certify4242 (r : List Nat) (listed : r ∈ ordersFor [4, 2, 4, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile orders4242 hints4242 coverage4242 replayWords4242 r listed

end Jones.TwelveCrossing.PackedProfiles
