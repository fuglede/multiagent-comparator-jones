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
import Proofs.TwelveCrossingPacked2442.Signed21
import Proofs.TwelveCrossingPacked2442.Signed22
import Proofs.TwelveCrossingPacked2442.Signed23
import Proofs.TwelveCrossingPacked2442.Signed24
import Proofs.TwelveCrossingPacked2442.Signed25
import Proofs.TwelveCrossingPacked2442.Signed26
import Proofs.TwelveCrossingPacked2442.Signed27
import Proofs.TwelveCrossingPacked2442.Signed28
import Proofs.TwelveCrossingPacked2442.Signed29
import Proofs.TwelveCrossingPacked2442.Signed30
import Proofs.TwelveCrossingPacked2442.Signed31
import Proofs.TwelveCrossingPacked2442.Signed32
import Proofs.TwelveCrossingPacked2442.Signed33
import Proofs.TwelveCrossingPacked2442.Signed34
import Proofs.TwelveCrossingPacked2442.Signed35
import Proofs.TwelveCrossingPacked2442.Signed36
import Proofs.TwelveCrossingPacked2442.Signed37
import Proofs.TwelveCrossingPacked2442.Signed38
import Proofs.TwelveCrossingPacked2442.Signed39

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P2442

private theorem checks2442 : CheckedSigningEntries entries2442 := by
  simp only [entries2442, List.map_append]
  exact batch0_checked.append
    (batch1_checked.append
    (batch2_checked.append
    (batch3_checked.append
    (batch4_checked.append
    (batch5_checked.append
    (batch6_checked.append
    (batch7_checked.append
    (batch8_checked.append
    (batch9_checked.append
    (batch10_checked.append
    (batch11_checked.append
    (batch12_checked.append
    (batch13_checked.append
    (batch14_checked.append
    (batch15_checked.append
    (batch16_checked.append
    (batch17_checked.append
    (batch18_checked.append
    (batch19_checked.append
    (batch20_checked.append
    (batch21_checked.append
    (batch22_checked.append
    (batch23_checked.append
    (batch24_checked.append
    (batch25_checked.append
    (batch26_checked.append
    (batch27_checked.append
    (batch28_checked.append
    (batch29_checked.append
    (batch30_checked.append
    (batch31_checked.append
    (batch32_checked.append
    (batch33_checked.append
    (batch34_checked.append
    (batch35_checked.append
    (batch36_checked.append
    (batch37_checked.append
    (batch38_checked))))))))))))))))))))))))))))))))))))))

/-- Every reversal-minimal order with multiplicities `[2, 4, 4, 2]` has a checked certificate. -/
theorem certify2442 (r : List Nat) (listed : r ∈ reversalOrdersFor [2, 4, 4, 2]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  checks2442.certify orders2442 r listed

end Jones.TwelveCrossing.PackedProfiles
