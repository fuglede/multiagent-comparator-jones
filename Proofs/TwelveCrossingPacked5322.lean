import Proofs.TwelveCrossingPacked5322.Orders
import Proofs.TwelveCrossingPacked5322.Metadata
import Proofs.TwelveCrossingPacked5322.Signed1
import Proofs.TwelveCrossingPacked5322.Signed2
import Proofs.TwelveCrossingPacked5322.Signed3
import Proofs.TwelveCrossingPacked5322.Signed4
import Proofs.TwelveCrossingPacked5322.Signed5
import Proofs.TwelveCrossingPacked5322.Signed6
import Proofs.TwelveCrossingPacked5322.Signed7
import Proofs.TwelveCrossingPacked5322.Signed8
import Proofs.TwelveCrossingPacked5322.Signed9
import Proofs.TwelveCrossingPacked5322.Signed10
import Proofs.TwelveCrossingPacked5322.Signed11
import Proofs.TwelveCrossingPacked5322.Signed12
import Proofs.TwelveCrossingPacked5322.Signed13
import Proofs.TwelveCrossingPacked5322.Signed14

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P5322

private theorem coverage5322 : signedCover entries5322 := by
  simp only [entries5322, List.map_append, signedCover_append_iff,
    coverage5322Batch0, coverage5322Batch1, coverage5322Batch2, coverage5322Batch3,
    coverage5322Batch4, coverage5322Batch5, coverage5322Batch6, coverage5322Batch7,
    coverage5322Batch8, coverage5322Batch9, coverage5322Batch10, coverage5322Batch11,
    coverage5322Batch12, coverage5322Batch13, and_true]

/-- Every order with multiplicities `[5, 3, 2, 2]` has a checked certificate. -/
theorem certify5322 (r : List Nat) (listed : r ∈ ordersFor [5, 3, 2, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile_of_signedCover orders5322 hints5322 coverage5322 replayWords5322 r listed

end Jones.TwelveCrossing.PackedProfiles
