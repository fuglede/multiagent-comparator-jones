import Proofs.TwelveCrossingPacked4233.Orders
import Proofs.TwelveCrossingPacked4233.Metadata
import Proofs.TwelveCrossingPacked4233.Signed1
import Proofs.TwelveCrossingPacked4233.Signed2
import Proofs.TwelveCrossingPacked4233.Signed3
import Proofs.TwelveCrossingPacked4233.Signed4
import Proofs.TwelveCrossingPacked4233.Signed5
import Proofs.TwelveCrossingPacked4233.Signed6
import Proofs.TwelveCrossingPacked4233.Signed7
import Proofs.TwelveCrossingPacked4233.Signed8
import Proofs.TwelveCrossingPacked4233.Signed9
import Proofs.TwelveCrossingPacked4233.Signed10
import Proofs.TwelveCrossingPacked4233.Signed11
import Proofs.TwelveCrossingPacked4233.Signed12
import Proofs.TwelveCrossingPacked4233.Signed13
import Proofs.TwelveCrossingPacked4233.Signed14

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P4233

private theorem coverage4233 : signedCover entries4233 := by
  simp only [entries4233, List.map_append, signedCover_append_iff,
    coverage4233Batch0, coverage4233Batch1, coverage4233Batch2, coverage4233Batch3,
    coverage4233Batch4, coverage4233Batch5, coverage4233Batch6, coverage4233Batch7,
    coverage4233Batch8, coverage4233Batch9, coverage4233Batch10, coverage4233Batch11,
    coverage4233Batch12, coverage4233Batch13, and_true]

/-- Every order with multiplicities `[4, 2, 3, 3]` has a checked certificate. -/
theorem certify4233 (r : List Nat) (listed : r ∈ ordersFor [4, 2, 3, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile_of_signedCover orders4233 hints4233 coverage4233 replayWords4233 r listed

end Jones.TwelveCrossing.PackedProfiles
