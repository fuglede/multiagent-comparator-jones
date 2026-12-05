import Proofs.TwelveCrossingPacked4332.Orders
import Proofs.TwelveCrossingPacked4332.Signed1
import Proofs.TwelveCrossingPacked4332.Signed2
import Proofs.TwelveCrossingPacked4332.Signed3
import Proofs.TwelveCrossingPacked4332.Signed4
import Proofs.TwelveCrossingPacked4332.Signed5
import Proofs.TwelveCrossingPacked4332.Signed6
import Proofs.TwelveCrossingPacked4332.Signed7
import Proofs.TwelveCrossingPacked4332.Signed8
import Proofs.TwelveCrossingPacked4332.Signed9
import Proofs.TwelveCrossingPacked4332.Signed10
import Proofs.TwelveCrossingPacked4332.Signed11
import Proofs.TwelveCrossingPacked4332.Signed12

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P4332

private theorem coverage4332 : signedCover entries4332 := by
  simp only [entries4332, List.map_append, signedCover_append_iff,
    coverage4332Batch0, coverage4332Batch1, coverage4332Batch2, coverage4332Batch3,
    coverage4332Batch4, coverage4332Batch5, coverage4332Batch6, coverage4332Batch7,
    coverage4332Batch8, coverage4332Batch9, coverage4332Batch10, coverage4332Batch11, and_true]

private theorem hints4332 : entries4332.all hintsChecked = true := by
  simp only [entries4332, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11]

private theorem replayWords4332 : entries4332.all replayWordsChecked = true := by
  simp only [entries4332, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11]

/-- Every reversal-minimal order with multiplicities `[4, 3, 3, 2]` has a checked certificate. -/
theorem certify4332 (r : List Nat) (listed : r ∈ reversalOrdersFor [4, 3, 3, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders4332 hints4332 coverage4332 replayWords4332 r listed

end Jones.TwelveCrossing.PackedProfiles
