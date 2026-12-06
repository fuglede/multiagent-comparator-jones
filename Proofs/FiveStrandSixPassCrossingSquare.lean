import Proofs.FiveStrandSixPassSample
import Proofs.JonesCrossingCube
import Proofs.MatchingLaurentEvaluation

/-! A six-pass square with three verified unknot corners and a
three-component smoothing whose Jones polynomial excludes the fourth. -/

namespace Jones.FiveStrandSixPass.CrossingSquare

open BoundaryMatchingTransfer CoxeterBraid CrossingCube Sample SparseLaurent

/-- Vary crossings at zero-based positions 20 and 22 in signing `3098638`. -/
def pattern : Pattern 4 := (signedWord 3098638).zipIdx.map fun (c,i) =>
  if i == 20 || i == 22 then .switchable c.index else .fixed c

private theorem square_signings : signings pattern =
    [signedWord 8341518, signedWord 4147214, signedWord 7292942, signedWord 3098638] := by
  decide +kernel

private def otherReplays : List (SignMask × Nat) := [
  (4147214,
    0x108000220004400014400009000510000518400360008580202600085800036000c40008480184a0006180100a0002180000e0002180080a000e180000e000d180100a000f181080e0005180080a0012181000e0011180000e0010180080a0014180000e0004182084e0012180100a0015181000e0015180000e0016183084e00031),
  (7292942,
    0x10800022000440001440000d00002400145000024001c40001462000d80051600009800a161000d802026002c580003600105800036000c4000c480284a0008180080a0002180000e0002180080a0012181000e0011180000e0002180000e0009180080a0014180000e0004182084e0012180100a0015181000e0015180000e0016183084e00031),
  (8341518,
    0x108000220004400014400009000514000090002140000d0002100015180202600245800026003058000300031200202800306006028000860400380034600202800086000038004060400380080a0014180000e0004182084e0012180100a0015181000e0015180000e0016183084e00031)
]

private theorem otherReplays_checked : otherReplays.all (fun (mask,packed) => checkPackedReplay mask packed) = true := by
  decide +kernel

private theorem unknot_of_otherReplay {mask : SignMask} (member : mask ∈ otherReplays.map Prod.fst) :
    IsUnknot ⟨4,signedWord mask⟩ := by
  obtain ⟨⟨source,packed⟩,row,equal⟩ := List.mem_map.mp member
  change source = mask at equal
  subst source
  exact isUnknot_of_checkPackedReplay (List.all_eq_true.mp otherReplays_checked (mask,packed) row)

theorem other_corners_are_unknots (w : BraidWord 4) (member : w ∈ signings pattern) (other : w ≠ signedWord 3098638) :
    IsUnknot ⟨4,w⟩ := by
  rw [square_signings] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | same
  · exact unknot_of_otherReplay (by decide +kernel)
  · exact unknot_of_otherReplay (by decide +kernel)
  · exact unknot_of_otherReplay (by decide +kernel)
  · exact (other same).elim

theorem smoothing_has_three_components : closureCount ((smoothAll pattern).map Crossing.index) = 3 := by
  rw [closureCount_eq_cycleCount, ← ClosurePermutation.cycleCountByUnion_eq]
  decide +kernel

private theorem positiveClosures : ∀ i : Fin 42, 0 < Strands5.model.closes i := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem smoothing_coefficient : jonesCoefficient ⟨4,smoothAll pattern⟩ (-4) = 0 := by
  rw [← matchingPolynomial_correct Strands5.model Strands5.vertical positiveClosures]
  decide +kernel

/-- The fourth corner is excluded by a coefficient of the smaller smoothed braid. -/
theorem fourth_corner_nonunit : jonesCoefficient ⟨4,signedWord 3098638⟩ ≠ oneCoefficient := by
  intro unit
  have member : signedWord 3098638 ∈ signings pattern := by rw [square_signings]; simp
  have smoothed := (corner_unit_iff_smoothed_of_other_unknots pattern member other_corners_are_unknots).mp unit
  have count : variableCount pattern = 2 := by decide +kernel
  rw [count] at smoothed
  have coefficient := congrFun smoothed (-4)
  rw [smoothing_coefficient] at coefficient
  exact (by decide : (0 : Int) ≠ loopPowerCoefficient 2 (-4)) coefficient

end Jones.FiveStrandSixPass.CrossingSquare
