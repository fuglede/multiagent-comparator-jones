import Proofs.TwelveCrossingPacked4422.Orders
import Proofs.TwelveCrossingPacked4422.Signed1
import Proofs.TwelveCrossingPacked4422.Signed2
import Proofs.TwelveCrossingPacked4422.Signed3
import Proofs.TwelveCrossingPacked4422.Signed4
import Proofs.TwelveCrossingPacked4422.Signed5
import Proofs.TwelveCrossingPacked4422.Signed6
import Proofs.TwelveCrossingPacked4422.Signed7
import Proofs.TwelveCrossingPacked4422.Signed8
import Proofs.TwelveCrossingPacked4422.Signed9
import Proofs.TwelveCrossingPacked4422.Signed10

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P4422

private theorem coverage4422 : signedCover entries4422 := by
  simp only [entries4422, List.map_append, signedCover_append_iff,
    coverage4422Batch0, coverage4422Batch1, coverage4422Batch2, coverage4422Batch3,
    coverage4422Batch4, coverage4422Batch5, coverage4422Batch6, coverage4422Batch7,
    coverage4422Batch8, coverage4422Batch9, and_true]

private theorem hints4422 : entries4422.all hintsChecked = true := by
  simp only [entries4422, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9]

private theorem replayWords4422 : entries4422.all replayWordsChecked = true := by
  simp only [entries4422, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9]

/-- Every reversal-minimal order with multiplicities `[4, 4, 2, 2]` has a checked certificate. -/
theorem certify4422 (r : List Nat) (listed : r ∈ reversalOrdersFor [4, 4, 2, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders4422 hints4422 coverage4422 replayWords4422 r listed

end Jones.TwelveCrossing.PackedProfiles
