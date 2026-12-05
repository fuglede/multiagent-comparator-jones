import Proofs.TwelveCrossingPacked3333.Orders
import Proofs.TwelveCrossingPacked3333.Signed1
import Proofs.TwelveCrossingPacked3333.Signed2
import Proofs.TwelveCrossingPacked3333.Signed3
import Proofs.TwelveCrossingPacked3333.Signed4
import Proofs.TwelveCrossingPacked3333.Signed5
import Proofs.TwelveCrossingPacked3333.Signed6
import Proofs.TwelveCrossingPacked3333.Signed7
import Proofs.TwelveCrossingPacked3333.Signed8
import Proofs.TwelveCrossingPacked3333.Signed9
import Proofs.TwelveCrossingPacked3333.Signed10
import Proofs.TwelveCrossingPacked3333.Signed11
import Proofs.TwelveCrossingPacked3333.Signed12
import Proofs.TwelveCrossingPacked3333.Signed13
import Proofs.TwelveCrossingPacked3333.Signed14
import Proofs.TwelveCrossingPacked3333.Signed15
import Proofs.TwelveCrossingPacked3333.Signed16
import Proofs.TwelveCrossingPacked3333.Signed17
import Proofs.TwelveCrossingPacked3333.Signed18
import Proofs.TwelveCrossingPacked3333.Signed19
import Proofs.TwelveCrossingPacked3333.Signed20

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3333

private theorem coverage3333 : signedCover entries3333 := by
  simp only [entries3333, List.map_append, signedCover_append_iff,
    coverage3333Batch0, coverage3333Batch1, coverage3333Batch2, coverage3333Batch3,
    coverage3333Batch4, coverage3333Batch5, coverage3333Batch6, coverage3333Batch7,
    coverage3333Batch8, coverage3333Batch9, coverage3333Batch10, coverage3333Batch11,
    coverage3333Batch12, coverage3333Batch13, coverage3333Batch14, coverage3333Batch15,
    coverage3333Batch16, coverage3333Batch17, coverage3333Batch18, coverage3333Batch19, and_true]

private theorem hints3333 : entries3333.all hintsChecked = true := by
  simp only [entries3333, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11, hintsBatch12, hintsBatch13, hintsBatch14,
    hintsBatch15, hintsBatch16, hintsBatch17, hintsBatch18, hintsBatch19]

private theorem replayWords3333 : entries3333.all replayWordsChecked = true := by
  simp only [entries3333, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11, replayBatch12, replayBatch13, replayBatch14,
    replayBatch15, replayBatch16, replayBatch17, replayBatch18, replayBatch19]

/-- Every reversal-minimal order with multiplicities `[3, 3, 3, 3]` has a checked certificate. -/
theorem certify3333 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 3, 3, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders3333 hints3333 coverage3333 replayWords3333 r listed

end Jones.TwelveCrossing.PackedProfiles
