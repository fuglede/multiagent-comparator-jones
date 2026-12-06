import Proofs.TwelveCrossingPacked2532.Orders
import Proofs.TwelveCrossingPacked2532.Signed1
import Proofs.TwelveCrossingPacked2532.Signed2
import Proofs.TwelveCrossingPacked2532.Signed3
import Proofs.TwelveCrossingPacked2532.Signed4
import Proofs.TwelveCrossingPacked2532.Signed5
import Proofs.TwelveCrossingPacked2532.Signed6
import Proofs.TwelveCrossingPacked2532.Signed7
import Proofs.TwelveCrossingPacked2532.Signed8
import Proofs.TwelveCrossingPacked2532.Signed9

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P2532

private theorem coverage2532 : signedCover entries2532 := by
  simp only [entries2532, List.map_append, signedCover_append_iff,
    coverage2532Batch0, coverage2532Batch1, coverage2532Batch2, coverage2532Batch3,
    coverage2532Batch4, coverage2532Batch5, coverage2532Batch6, coverage2532Batch7,
    coverage2532Batch8, and_true]

private theorem hints2532 : entries2532.all hintsChecked = true := by
  simp only [entries2532, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8]

private theorem replayWords2532 : entries2532.all replayWordsChecked = true := by
  simp only [entries2532, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8]

/-- Every reversal-minimal order with multiplicities `[2, 5, 3, 2]` has a checked certificate. -/
theorem certify2532 (r : List Nat) (listed : r ∈ reversalOrdersFor [2, 5, 3, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders2532 hints2532 coverage2532 replayWords2532 r listed

end Jones.TwelveCrossing.PackedProfiles
