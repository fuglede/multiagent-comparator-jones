import Proofs.TwelveCrossingPacked3522.Orders
import Proofs.TwelveCrossingPacked3522.Signed1
import Proofs.TwelveCrossingPacked3522.Signed2
import Proofs.TwelveCrossingPacked3522.Signed3
import Proofs.TwelveCrossingPacked3522.Signed4
import Proofs.TwelveCrossingPacked3522.Signed5
import Proofs.TwelveCrossingPacked3522.Signed6
import Proofs.TwelveCrossingPacked3522.Signed7
import Proofs.TwelveCrossingPacked3522.Signed8
import Proofs.TwelveCrossingPacked3522.Signed9
import Proofs.TwelveCrossingPacked3522.Signed10
import Proofs.TwelveCrossingPacked3522.Signed11
import Proofs.TwelveCrossingPacked3522.Signed12
import Proofs.TwelveCrossingPacked3522.Signed13
import Proofs.TwelveCrossingPacked3522.Signed14
import Proofs.TwelveCrossingPacked3522.Signed15
import Proofs.TwelveCrossingPacked3522.Signed16
import Proofs.TwelveCrossingPacked3522.Signed17

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3522

private theorem coverage3522 : signedCover entries3522 := by
  simp only [entries3522, List.map_append, signedCover_append_iff,
    coverage3522Batch0, coverage3522Batch1, coverage3522Batch2, coverage3522Batch3,
    coverage3522Batch4, coverage3522Batch5, coverage3522Batch6, coverage3522Batch7,
    coverage3522Batch8, coverage3522Batch9, coverage3522Batch10, coverage3522Batch11,
    coverage3522Batch12, coverage3522Batch13, coverage3522Batch14, coverage3522Batch15,
    coverage3522Batch16, and_true]

private theorem hints3522 : entries3522.all hintsChecked = true := by
  simp only [entries3522, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11, hintsBatch12, hintsBatch13, hintsBatch14,
    hintsBatch15, hintsBatch16]

private theorem replayWords3522 : entries3522.all replayWordsChecked = true := by
  simp only [entries3522, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11, replayBatch12, replayBatch13, replayBatch14,
    replayBatch15, replayBatch16]

/-- Every reversal-minimal order with multiplicities `[3, 5, 2, 2]` has a checked certificate. -/
theorem certify3522 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 5, 2, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders3522 hints3522 coverage3522 replayWords3522 r listed

end Jones.TwelveCrossing.PackedProfiles
