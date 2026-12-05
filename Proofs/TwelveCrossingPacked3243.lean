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
import Proofs.TwelveCrossingPacked3243.Signed13
import Proofs.TwelveCrossingPacked3243.Signed14
import Proofs.TwelveCrossingPacked3243.Signed15
import Proofs.TwelveCrossingPacked3243.Signed16
import Proofs.TwelveCrossingPacked3243.Signed17
import Proofs.TwelveCrossingPacked3243.Signed18
import Proofs.TwelveCrossingPacked3243.Signed19
import Proofs.TwelveCrossingPacked3243.Signed20
import Proofs.TwelveCrossingPacked3243.Signed21
import Proofs.TwelveCrossingPacked3243.Signed22
import Proofs.TwelveCrossingPacked3243.Signed23

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open P3243

private theorem checks3243 : CheckedSigningEntries entries3243 := by
  simp only [entries3243, List.map_append]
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
    (batch22_checked))))))))))))))))))))))

/-- Every reversal-minimal order with multiplicities `[3, 2, 4, 3]` has a checked certificate. -/
theorem certify3243 (r : List Nat) (listed : r ∈ reversalOrdersFor [3, 2, 4, 3]) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  checks3243.certify orders3243 r listed

end Jones.TwelveCrossing.PackedProfiles
