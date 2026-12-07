import Proofs.TwelveCrossingPacked4323.Orders
import Proofs.TwelveCrossingPacked4323.Metadata
import Proofs.TwelveCrossingPacked4323.Signed1
import Proofs.TwelveCrossingPacked4323.Signed2
import Proofs.TwelveCrossingPacked4323.Signed3
import Proofs.TwelveCrossingPacked4323.Signed4
import Proofs.TwelveCrossingPacked4323.Signed5
import Proofs.TwelveCrossingPacked4323.Signed6
import Proofs.TwelveCrossingPacked4323.Signed7
import Proofs.TwelveCrossingPacked4323.Signed8
import Proofs.TwelveCrossingPacked4323.Signed9
import Proofs.TwelveCrossingPacked4323.Signed10

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P4323

private theorem coverage4323 : signedCover entries4323 := by
  simp only [entries4323, List.map_append, signedCover_append_iff,
    coverage4323Batch0, coverage4323Batch1, coverage4323Batch2, coverage4323Batch3, coverage4323Batch4, coverage4323Batch5, coverage4323Batch6, coverage4323Batch7, coverage4323Batch8, coverage4323Batch9, and_true]

/-- Every order with multiplicities `[4, 3, 2, 3]` has a checked certificate. -/
theorem certify4323 (r : List Nat) (listed : r ∈ ordersFor [4, 3, 2, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile_of_signedCover orders4323 hints4323 coverage4323 replayWords4323 r listed

end Jones.TwelveCrossing.PackedProfiles
