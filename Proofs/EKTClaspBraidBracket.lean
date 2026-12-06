import Proofs.EKTClaspBraid
import Proofs.GaussPortBracket

/-! Bracket comparison for the first four Vogel insertions in the EKT
braid certificate. -/

namespace Jones.EKT

open GaussReidemeister

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem first_four_checked : (List.range 4).all (fun i =>
    checkPortBigon (below unitCandidateBraidCode (31+2*i+2)) (below unitCandidateBraidCode (31+2*i))
      (31+2*i) (31+2*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem base_code : below unitCandidateBraidCode 31 = unitCandidateCode := by
  decide +kernel

/-- The 39-crossing Gauss diagram obtained by the first four insertions
has the same bracket as the original 31-crossing Gauss diagram. -/
theorem unitCandidate_firstFourBigons_bracket :
    (portDiagram (below unitCandidateBraidCode 39)).bracket = (portDiagram unitCandidateCode).bracket := by
  rw [← base_code]
  exact nestedPortBigons_sound unitCandidateBraidCode 31 4 fun i hi =>
    List.all_eq_true.mp first_four_checked i (List.mem_range.mpr hi)

theorem unitCandidateBraid_writhe :
    (unitCandidateBraid.word.map fun c => c.sign.exponent).sum = unitCandidateWrithe := by
  rw [unitCandidate_writhe]
  decide +kernel

end Jones.EKT
