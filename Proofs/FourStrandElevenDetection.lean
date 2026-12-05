import Proofs.FourStrandElevenBandReplays
import Proofs.FourStrandElevenCertificate.Part0
import Proofs.FourStrandElevenCertificate.Part1
import Proofs.FourStrandElevenCertificate.Part2
import Proofs.FourStrandElevenCertificate.Part3
import Proofs.FourStrandElevenCertificate.Part4
import Proofs.FourStrandElevenCertificate.Part5

/-!
# Jones detects the unknot through eleven braid crossings

The explicit unsigned orders in the certificate modules are checked by
prefix against the
generated reflection-minimal orders. The independent Boolean checks
certify the signed cover using the sound replay and trace tests.
-/

namespace Jones.FourStrandEleven

open FourStrandMinimalOrder
open FourStrandNine (Indices)

section CoverCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open Certificate

private def certifiedOrders : List Indices := [orders0, orders1, orders2, orders3, orders4, orders5].flatten

private theorem prefix_list : rootPrefixes = [
  [1,0,0,0], [1,0,0,1], [1,0,0,2], [1,0,1,0], [1,0,1,1], [1,0,1,2], [1,0,2,1], [1,0,2,2],
  [1,1,0,0], [1,1,0,1], [1,1,0,2], [1,1,1,0], [1,1,1,1], [1,1,1,2], [1,1,2,1], [1,1,2,2],
  [1,2,1,0], [1,2,1,1], [1,2,1,2], [1,2,2,1], [1,2,2,2]
] := by decide +kernel

private theorem prefix0_certified :
    reflectedRootsFrom [1,0,0,0] = (certifiedOrders.drop 0).take 226 := by decide +kernel

private theorem prefix1_certified :
    reflectedRootsFrom [1,0,0,1] = (certifiedOrders.drop 226).take 116 := by decide +kernel

private theorem prefix2_certified :
    reflectedRootsFrom [1,0,0,2] = (certifiedOrders.drop 342).take 76 := by decide +kernel

private theorem prefix3_certified :
    reflectedRootsFrom [1,0,1,0] = (certifiedOrders.drop 418).take 32 := by decide +kernel

private theorem prefix4_certified :
    reflectedRootsFrom [1,0,1,1] = (certifiedOrders.drop 450).take 15 := by decide +kernel

private theorem prefix5_certified :
    reflectedRootsFrom [1,0,1,2] = [] := by decide +kernel

private theorem prefix6_certified :
    reflectedRootsFrom [1,0,2,1] = (certifiedOrders.drop 465).take 2 := by decide +kernel

private theorem prefix7_certified :
    reflectedRootsFrom [1,0,2,2] = [] := by decide +kernel

private theorem prefix8_certified :
    reflectedRootsFrom [1,1,0,0] = [] := by decide +kernel

private theorem prefix9_certified :
    reflectedRootsFrom [1,1,0,1] = [] := by decide +kernel

private theorem prefix10_certified :
    reflectedRootsFrom [1,1,0,2] = [] := by decide +kernel

private theorem prefix11_certified :
    reflectedRootsFrom [1,1,1,0] = [] := by decide +kernel

private theorem prefix12_certified :
    reflectedRootsFrom [1,1,1,1] = [] := by decide +kernel

private theorem prefix13_certified :
    reflectedRootsFrom [1,1,1,2] = [] := by decide +kernel

private theorem prefix14_certified :
    reflectedRootsFrom [1,1,2,1] = [] := by decide +kernel

private theorem prefix15_certified :
    reflectedRootsFrom [1,1,2,2] = [] := by decide +kernel

private theorem prefix16_certified :
    reflectedRootsFrom [1,2,1,0] = [] := by decide +kernel

private theorem prefix17_certified :
    reflectedRootsFrom [1,2,1,1] = [] := by decide +kernel

private theorem prefix18_certified :
    reflectedRootsFrom [1,2,1,2] = [] := by decide +kernel

private theorem prefix19_certified :
    reflectedRootsFrom [1,2,2,1] = [] := by decide +kernel

private theorem prefix20_certified :
    reflectedRootsFrom [1,2,2,2] = [] := by decide +kernel

private theorem certifiedOrders_eq : reflectedRoots = certifiedOrders := by
  rw [reflectedRoots, rootsWith_eq_flatMap, List.filter_flatMap]
  change rootPrefixes.flatMap reflectedRootsFrom = certifiedOrders
  rw [prefix_list]
  simp only [List.flatMap_cons, List.flatMap_nil,
    prefix0_certified, prefix1_certified, prefix2_certified, prefix3_certified,
    prefix4_certified, prefix5_certified, prefix6_certified, prefix7_certified,
    prefix8_certified, prefix9_certified, prefix10_certified, prefix11_certified,
    prefix12_certified, prefix13_certified, prefix14_certified, prefix15_certified,
    prefix16_certified, prefix17_certified, prefix18_certified, prefix19_certified,
    prefix20_certified]
  rfl

private theorem reflectedCover_checked : reflectedRoots.all fastCoveredRoot = true := by
  rw [certifiedOrders_eq]
  simp [certifiedOrders, List.all_append,
    orders0_covered, orders1_covered, orders2_covered, orders3_covered, orders4_covered,
    orders5_covered]

end CoverCertificate

/-- A knot closure with at most eleven braid crossings and unit normalized
Jones polynomial is Markov equivalent to the one-strand unknot. -/
theorem detects_for_word_length_le_eleven (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_word_length_le_eleven_of_reflected_cover reflectedCover_checked remaining_isUnknot
    b length knot unit

end Jones.FourStrandEleven
