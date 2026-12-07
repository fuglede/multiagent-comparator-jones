import Proofs.TwelveCrossingPacked3252.Orders
import Proofs.TwelveCrossingPacked3252.Signed1
import Proofs.TwelveCrossingPacked3252.Signed2
import Proofs.TwelveCrossingPacked3252.Signed3
import Proofs.TwelveCrossingPacked3252.Signed4
import Proofs.TwelveCrossingPacked3252.Signed5
import Proofs.TwelveCrossingPacked3252.Signed6
import Proofs.TwelveCrossingPacked3252.Signed7
import Proofs.TwelveCrossingPacked3252.Signed8
import Proofs.TwelveCrossingPacked3252.Signed9
import Proofs.TwelveCrossingPacked3252.Signed10
import Proofs.TwelveCrossingPacked3252.Signed11
import Proofs.TwelveCrossingPacked3252.Signed12

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3252

private theorem coverage3252 : signedCover entries3252 := by
  simp only [entries3252, List.map_append, signedCover_append_iff,
    coverage3252Batch0, coverage3252Batch1, coverage3252Batch2, coverage3252Batch3,
    coverage3252Batch4, coverage3252Batch5, coverage3252Batch6, coverage3252Batch7,
    coverage3252Batch8, coverage3252Batch9, coverage3252Batch10, coverage3252Batch11, and_true]

private theorem hints3252 : entries3252.all hintsChecked = true := by
  simp only [entries3252, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11]

private theorem replayWords3252 : entries3252.all replayWordsChecked = true := by
  simp only [entries3252, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11]

/-- Every reversal-minimal order with multiplicities `[3, 2, 5, 2]` has a checked certificate. -/
theorem certify3252 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 2, 5, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders3252 hints3252 coverage3252 replayWords3252 r listed

end Jones.TwelveCrossing.PackedProfiles
