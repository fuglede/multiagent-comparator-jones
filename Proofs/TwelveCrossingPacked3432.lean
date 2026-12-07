import Proofs.TwelveCrossingPacked3432.Orders
import Proofs.TwelveCrossingPacked3432.Signed1
import Proofs.TwelveCrossingPacked3432.Signed2
import Proofs.TwelveCrossingPacked3432.Signed3
import Proofs.TwelveCrossingPacked3432.Signed4
import Proofs.TwelveCrossingPacked3432.Signed5
import Proofs.TwelveCrossingPacked3432.Signed6
import Proofs.TwelveCrossingPacked3432.Signed7
import Proofs.TwelveCrossingPacked3432.Signed8
import Proofs.TwelveCrossingPacked3432.Signed9
import Proofs.TwelveCrossingPacked3432.Signed10
import Proofs.TwelveCrossingPacked3432.Signed11
import Proofs.TwelveCrossingPacked3432.Signed12
import Proofs.TwelveCrossingPacked3432.Signed13
import Proofs.TwelveCrossingPacked3432.Signed14
import Proofs.TwelveCrossingPacked3432.Signed15
import Proofs.TwelveCrossingPacked3432.Signed16
import Proofs.TwelveCrossingPacked3432.Signed17
import Proofs.TwelveCrossingPacked3432.Signed18
import Proofs.TwelveCrossingPacked3432.Signed19
import Proofs.TwelveCrossingPacked3432.Signed20
import Proofs.TwelveCrossingPacked3432.Signed21
import Proofs.TwelveCrossingPacked3432.Signed22
import Proofs.TwelveCrossingPacked3432.Signed23
import Proofs.TwelveCrossingPacked3432.Signed24
import Proofs.TwelveCrossingPacked3432.Signed25
import Proofs.TwelveCrossingPacked3432.Signed26
import Proofs.TwelveCrossingPacked3432.Signed27
import Proofs.TwelveCrossingPacked3432.Signed28
import Proofs.TwelveCrossingPacked3432.Signed29
import Proofs.TwelveCrossingPacked3432.Signed30
import Proofs.TwelveCrossingPacked3432.Signed31

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3432

private theorem coverage3432 : signedCover entries3432 := by
  simp only [entries3432, List.map_append, signedCover_append_iff,
    coverage3432Batch0, coverage3432Batch1, coverage3432Batch2, coverage3432Batch3,
    coverage3432Batch4, coverage3432Batch5, coverage3432Batch6, coverage3432Batch7,
    coverage3432Batch8, coverage3432Batch9, coverage3432Batch10, coverage3432Batch11,
    coverage3432Batch12, coverage3432Batch13, coverage3432Batch14, coverage3432Batch15,
    coverage3432Batch16, coverage3432Batch17, coverage3432Batch18, coverage3432Batch19,
    coverage3432Batch20, coverage3432Batch21, coverage3432Batch22, coverage3432Batch23,
    coverage3432Batch24, coverage3432Batch25, coverage3432Batch26, coverage3432Batch27,
    coverage3432Batch28, coverage3432Batch29, coverage3432Batch30, and_true]

private theorem hints3432 : entries3432.all hintsChecked = true := by
  simp only [entries3432, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11, hintsBatch12, hintsBatch13, hintsBatch14,
    hintsBatch15, hintsBatch16, hintsBatch17, hintsBatch18, hintsBatch19,
    hintsBatch20, hintsBatch21, hintsBatch22, hintsBatch23, hintsBatch24,
    hintsBatch25, hintsBatch26, hintsBatch27, hintsBatch28, hintsBatch29,
    hintsBatch30]

private theorem replayWords3432 : entries3432.all replayWordsChecked = true := by
  simp only [entries3432, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11, replayBatch12, replayBatch13, replayBatch14,
    replayBatch15, replayBatch16, replayBatch17, replayBatch18, replayBatch19,
    replayBatch20, replayBatch21, replayBatch22, replayBatch23, replayBatch24,
    replayBatch25, replayBatch26, replayBatch27, replayBatch28, replayBatch29,
    replayBatch30]

/-- Every reversal-minimal order with multiplicities `[3, 4, 3, 2]` has a checked certificate. -/
theorem certify3432 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 4, 3, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders3432 hints3432 coverage3432 replayWords3432 r listed

end Jones.TwelveCrossing.PackedProfiles
