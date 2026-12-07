import Proofs.TwelveCrossingPacked2442.Orders
import Proofs.TwelveCrossingPacked2442.Signed1
import Proofs.TwelveCrossingPacked2442.Signed2
import Proofs.TwelveCrossingPacked2442.Signed3
import Proofs.TwelveCrossingPacked2442.Signed4
import Proofs.TwelveCrossingPacked2442.Signed5
import Proofs.TwelveCrossingPacked2442.Signed6
import Proofs.TwelveCrossingPacked2442.Signed7
import Proofs.TwelveCrossingPacked2442.Signed8
import Proofs.TwelveCrossingPacked2442.Signed9
import Proofs.TwelveCrossingPacked2442.Signed10
import Proofs.TwelveCrossingPacked2442.Signed11
import Proofs.TwelveCrossingPacked2442.Signed12
import Proofs.TwelveCrossingPacked2442.Signed13
import Proofs.TwelveCrossingPacked2442.Signed14
import Proofs.TwelveCrossingPacked2442.Signed15
import Proofs.TwelveCrossingPacked2442.Signed16
import Proofs.TwelveCrossingPacked2442.Signed17
import Proofs.TwelveCrossingPacked2442.Signed18
import Proofs.TwelveCrossingPacked2442.Signed19
import Proofs.TwelveCrossingPacked2442.Signed20

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open P2442

private theorem coverage2442 : signedCover entries2442 := by
  simp only [entries2442, List.map_append, signedCover_append_iff,
    coverage2442Batch0, coverage2442Batch1, coverage2442Batch2, coverage2442Batch3,
    coverage2442Batch4, coverage2442Batch5, coverage2442Batch6, coverage2442Batch7,
    coverage2442Batch8, coverage2442Batch9, coverage2442Batch10, coverage2442Batch11,
    coverage2442Batch12, coverage2442Batch13, coverage2442Batch14, coverage2442Batch15,
    coverage2442Batch16, coverage2442Batch17, coverage2442Batch18, coverage2442Batch19, and_true]

private theorem hints2442 : entries2442.all hintsChecked = true := by
  simp only [entries2442, List.map_append, List.all_append, Bool.true_and,
    hintsBatch0, hintsBatch1, hintsBatch2, hintsBatch3, hintsBatch4,
    hintsBatch5, hintsBatch6, hintsBatch7, hintsBatch8, hintsBatch9,
    hintsBatch10, hintsBatch11, hintsBatch12, hintsBatch13, hintsBatch14,
    hintsBatch15, hintsBatch16, hintsBatch17, hintsBatch18, hintsBatch19]

private theorem replayWords2442 : entries2442.all replayWordsChecked = true := by
  simp only [entries2442, List.map_append, List.all_append, Bool.true_and,
    replayBatch0, replayBatch1, replayBatch2, replayBatch3, replayBatch4,
    replayBatch5, replayBatch6, replayBatch7, replayBatch8, replayBatch9,
    replayBatch10, replayBatch11, replayBatch12, replayBatch13, replayBatch14,
    replayBatch15, replayBatch16, replayBatch17, replayBatch18, replayBatch19]

/-- Every reversal-minimal order with multiplicities `[2, 4, 4, 2]` has a checked certificate. -/
theorem certify2442 (r : List Nat) (listed : r ∈ reversalOrdersFor [2, 4, 4, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders2442 hints2442 coverage2442 replayWords2442 r listed

end Jones.TwelveCrossing.PackedProfiles
