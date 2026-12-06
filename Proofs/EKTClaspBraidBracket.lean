import Proofs.EKTClaspBraidBigons
import Proofs.EKTClaspPorts

/-! Bracket and writhe comparisons for the EKT braid certificate. -/

namespace Jones.EKT

open GaussReidemeister PortBracket

/-- The 39-crossing Gauss diagram obtained by the first four insertions
has the same bracket as the original 31-crossing Gauss diagram. -/
theorem unitCandidate_firstFourBigons_bracket :
    (portDiagram (below unitCandidateBraidCode 39)).bracket = (portDiagram unitCandidateCode).bracket :=
  unitCandidate_bigonStage_bracket 4 (by decide)

theorem unitCandidateBraid_writhe :
    (unitCandidateBraid.word.map fun c => c.sign.exponent).sum = unitCandidateWrithe := by
  rw [unitCandidate_writhe]
  decide +kernel

theorem unitCandidateBraid_jones_eq_claspCode :
    jonesCoefficient unitCandidateBraid = (portDiagram unitCandidateCode).normalized 3 := by
  rw [← braidDiagram_normalized, unitCandidateBraid_writhe, unitCandidate_writhe]
  funext e
  unfold Diagram.normalized
  rw [unitCandidateBraid_bracket_eq_claspCode]

theorem unitCandidateBraid_jones_eq_portDrawing :
    jonesCoefficient unitCandidateBraid = (claspPortDiagram unitCandidateClaspWord).normalized 3 := by
  rw [unitCandidateBraid_jones_eq_claspCode]
  funext e
  unfold Diagram.normalized
  rw [unitCandidateCode_bracket_eq_portDrawing]

end Jones.EKT
