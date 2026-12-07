import Proofs.TwelveCrossingPacked2352.Orders
import Proofs.TwelveCrossingPacked2352.Signed1
import Proofs.TwelveCrossingPacked2352.Signed2
import Proofs.TwelveCrossingPacked2352.Signed3
import Proofs.TwelveCrossingPacked2352.Signed4
import Proofs.TwelveCrossingPacked2352.Signed5
import Proofs.TwelveCrossingPacked2352.Signed6
import Proofs.TwelveCrossingPacked2352.Signed7
import Proofs.TwelveCrossingPacked2352.Signed8

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P2352

private theorem coverage2352 : signedCover entries2352 := by
  simp only [entries2352, List.map_append, signedCover_append_iff,
    coverage2352Batch0, coverage2352Batch1, coverage2352Batch2, coverage2352Batch3,
    coverage2352Batch4, coverage2352Batch5, coverage2352Batch6, coverage2352Batch7, and_true]

private theorem hints2352 : entries2352.all hintsChecked = true := by
  simp only [entries2352, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7]

private theorem replayWords2352 : entries2352.all replayWordsChecked = true := by
  simp only [entries2352, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7]

/-- Every reversal-minimal order with multiplicities `[2, 3, 5, 2]` has a checked certificate. -/
theorem certify2352 (r : List Nat) (listed : r ∈ reversalOrdersFor [2, 3, 5, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders2352 hints2352 coverage2352 replayWords2352 r listed

end Jones.TwelveCrossing.PackedProfiles
