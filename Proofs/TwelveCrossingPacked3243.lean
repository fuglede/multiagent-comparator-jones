import Proofs.TwelveCrossingPacked3243.Orders
import Proofs.TwelveCrossingPacked3243.Signed1
import Proofs.TwelveCrossingPacked3243.Signed2
import Proofs.TwelveCrossingPacked3243.Signed3
import Proofs.TwelveCrossingPacked3243.Signed4
import Proofs.TwelveCrossingPacked3243.Signed5
import Proofs.TwelveCrossingPacked3243.Signed6
import Proofs.TwelveCrossingPacked3243.Signed7
import Proofs.TwelveCrossingPacked3243.Signed8
import Proofs.TwelveCrossingPacked3243.Signed9
import Proofs.TwelveCrossingPacked3243.Signed10
import Proofs.TwelveCrossingPacked3243.Signed11
import Proofs.TwelveCrossingPacked3243.Signed12

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P3243

private theorem coverage3243 : signedCover entries3243 := by
  simp only [entries3243, List.map_append, signedCover_append_iff,
    coverage3243Batch0, coverage3243Batch1, coverage3243Batch2, coverage3243Batch3,
    coverage3243Batch4, coverage3243Batch5, coverage3243Batch6, coverage3243Batch7,
    coverage3243Batch8, coverage3243Batch9, coverage3243Batch10, coverage3243Batch11, and_true]

private theorem hints3243 : entries3243.all hintsChecked = true := by
  simp only [entries3243, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11]

private theorem replayWords3243 : entries3243.all replayWordsChecked = true := by
  simp only [entries3243, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11]

/-- Every reversal-minimal order with multiplicities `[3, 2, 4, 3]` has a checked certificate. -/
theorem certify3243 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 2, 4, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders3243 hints3243 coverage3243 replayWords3243 r listed

end Jones.TwelveCrossing.PackedProfiles
