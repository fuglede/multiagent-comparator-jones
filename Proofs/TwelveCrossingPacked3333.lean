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
import Proofs.TwelveCrossingPacked3333.Signed21
import Proofs.TwelveCrossingPacked3333.Signed22
import Proofs.TwelveCrossingPacked3333.Signed23
import Proofs.TwelveCrossingPacked3333.Signed24
import Proofs.TwelveCrossingPacked3333.Signed25
import Proofs.TwelveCrossingPacked3333.Signed26
import Proofs.TwelveCrossingPacked3333.Signed27
import Proofs.TwelveCrossingPacked3333.Signed28
import Proofs.TwelveCrossingPacked3333.Signed29
import Proofs.TwelveCrossingPacked3333.Signed30
import Proofs.TwelveCrossingPacked3333.Signed31
import Proofs.TwelveCrossingPacked3333.Signed32
import Proofs.TwelveCrossingPacked3333.Signed33
import Proofs.TwelveCrossingPacked3333.Signed34
import Proofs.TwelveCrossingPacked3333.Signed35
import Proofs.TwelveCrossingPacked3333.Signed36
import Proofs.TwelveCrossingPacked3333.Signed37
import Proofs.TwelveCrossingPacked3333.Signed38
import Proofs.TwelveCrossingPacked3333.Signed39
import Proofs.TwelveCrossingPacked3333.Signed40

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P3333

private theorem checks3333 : CheckedSigningEntries entries3333 := by
  simp only [entries3333, List.map_append]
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
    (batch38_checked.append
    (batch39_checked)))))))))))))))))))))))))))))))))))))))

/-- Every reversal-minimal order with multiplicities `[3, 3, 3, 3]` has a checked certificate. -/
theorem certify3333 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 3, 3, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  checks3333.certify orders3333 r listed

end Jones.TwelveCrossing.PackedProfiles
