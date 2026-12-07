import Proofs.TwelveCrossingPacked3342.Orders
import Proofs.TwelveCrossingPacked3342.Signed1
import Proofs.TwelveCrossingPacked3342.Signed2
import Proofs.TwelveCrossingPacked3342.Signed3
import Proofs.TwelveCrossingPacked3342.Signed4
import Proofs.TwelveCrossingPacked3342.Signed5
import Proofs.TwelveCrossingPacked3342.Signed6
import Proofs.TwelveCrossingPacked3342.Signed7
import Proofs.TwelveCrossingPacked3342.Signed8
import Proofs.TwelveCrossingPacked3342.Signed9
import Proofs.TwelveCrossingPacked3342.Signed10
import Proofs.TwelveCrossingPacked3342.Signed11
import Proofs.TwelveCrossingPacked3342.Signed12
import Proofs.TwelveCrossingPacked3342.Signed13
import Proofs.TwelveCrossingPacked3342.Signed14
import Proofs.TwelveCrossingPacked3342.Signed15
import Proofs.TwelveCrossingPacked3342.Signed16
import Proofs.TwelveCrossingPacked3342.Signed17
import Proofs.TwelveCrossingPacked3342.Signed18
import Proofs.TwelveCrossingPacked3342.Signed19
import Proofs.TwelveCrossingPacked3342.Signed20
import Proofs.TwelveCrossingPacked3342.Signed21
import Proofs.TwelveCrossingPacked3342.Signed22
import Proofs.TwelveCrossingPacked3342.Signed23
import Proofs.TwelveCrossingPacked3342.Signed24
import Proofs.TwelveCrossingPacked3342.Signed25
import Proofs.TwelveCrossingPacked3342.Signed26
import Proofs.TwelveCrossingPacked3342.Signed27
import Proofs.TwelveCrossingPacked3342.Signed28
import Proofs.TwelveCrossingPacked3342.Signed29
import Proofs.TwelveCrossingPacked3342.Signed30
import Proofs.TwelveCrossingPacked3342.Signed31
import Proofs.TwelveCrossingPacked3342.Signed32
import Proofs.TwelveCrossingPacked3342.Signed33
import Proofs.TwelveCrossingPacked3342.Signed34
import Proofs.TwelveCrossingPacked3342.Signed35
import Proofs.TwelveCrossingPacked3342.Signed36
import Proofs.TwelveCrossingPacked3342.Signed37
import Proofs.TwelveCrossingPacked3342.Signed38
import Proofs.TwelveCrossingPacked3342.Signed39
import Proofs.TwelveCrossingPacked3342.Signed40

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3342

private theorem coverage3342 : signedCover entries3342 := by
  simp only [entries3342, List.map_append, signedCover_append_iff,
    coverage3342Batch0, coverage3342Batch1, coverage3342Batch2, coverage3342Batch3,
    coverage3342Batch4, coverage3342Batch5, coverage3342Batch6, coverage3342Batch7,
    coverage3342Batch8, coverage3342Batch9, coverage3342Batch10, coverage3342Batch11,
    coverage3342Batch12, coverage3342Batch13, coverage3342Batch14, coverage3342Batch15,
    coverage3342Batch16, coverage3342Batch17, coverage3342Batch18, coverage3342Batch19,
    coverage3342Batch20, coverage3342Batch21, coverage3342Batch22, coverage3342Batch23,
    coverage3342Batch24, coverage3342Batch25, coverage3342Batch26, coverage3342Batch27,
    coverage3342Batch28, coverage3342Batch29, coverage3342Batch30, coverage3342Batch31,
    coverage3342Batch32, coverage3342Batch33, coverage3342Batch34, coverage3342Batch35,
    coverage3342Batch36, coverage3342Batch37, coverage3342Batch38, coverage3342Batch39, and_true]

private theorem hints3342 : entries3342.all hintsChecked = true := by
  simp only [entries3342, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11, hintsBatch12, hintsBatch13, hintsBatch14,
    hintsBatch15, hintsBatch16, hintsBatch17, hintsBatch18, hintsBatch19,
    hintsBatch20, hintsBatch21, hintsBatch22, hintsBatch23, hintsBatch24,
    hintsBatch25, hintsBatch26, hintsBatch27, hintsBatch28, hintsBatch29,
    hintsBatch30, hintsBatch31, hintsBatch32, hintsBatch33, hintsBatch34,
    hintsBatch35, hintsBatch36, hintsBatch37, hintsBatch38, hintsBatch39]

private theorem replayWords3342 : entries3342.all replayWordsChecked = true := by
  simp only [entries3342, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11, replayBatch12, replayBatch13, replayBatch14,
    replayBatch15, replayBatch16, replayBatch17, replayBatch18, replayBatch19,
    replayBatch20, replayBatch21, replayBatch22, replayBatch23, replayBatch24,
    replayBatch25, replayBatch26, replayBatch27, replayBatch28, replayBatch29,
    replayBatch30, replayBatch31, replayBatch32, replayBatch33, replayBatch34,
    replayBatch35, replayBatch36, replayBatch37, replayBatch38, replayBatch39]

/-- Every reversal-minimal order with multiplicities `[3, 3, 4, 2]` has a checked certificate. -/
theorem certify3342 (r : List Nat) (listed : r ∈ ordersFor [3, 3, 4, 2])
    (minimum : reversalMinimum 4 r = true) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders3342 hints3342 coverage3342 replayWords3342 r
    (List.mem_filter.mpr ⟨listed, minimum⟩)

end Jones.TwelveCrossing.PackedProfiles
