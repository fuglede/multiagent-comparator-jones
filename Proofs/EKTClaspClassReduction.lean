import Proofs.EKTClaspClassReduction.BatchA
import Proofs.EKTClaspClassReduction.BatchB
import Proofs.EKTClaspClassReduction.BatchC
import Proofs.EKTClaspClassReduction.BatchD

/-! Reidemeister certificates for the twenty clasp words selected by the
bounded three-twist survey. Each certificate gives a spanning circuit in
the clasp diagram, its oriented Gauss code, and a checked reduction. -/

namespace Jones.EKT

open DirectedCutComponents ResolutionComponents GaussReidemeister SparseLaurent

private def certificates : List ClaspCertificate :=
  claspCertificatesA ++ claspCertificatesB ++ claspCertificatesC ++ claspCertificatesD

private theorem certificates_checked : certificates.all ClaspCertificate.check = true := by
  simp [certificates, List.all_append, claspCertificatesA_checked, claspCertificatesB_checked,
    claspCertificatesC_checked, claspCertificatesD_checked]

/-- Selected clasp words in order of increasing word length. -/
def claspClassRepresentatives : List (BraidWord 3) := certificates.map ClaspCertificate.word

/-- Oriented Gauss codes of the checked clasp representatives. -/
def claspClassCodes : List Code := certificates.map ClaspCertificate.code

theorem claspClassCode_reduces {code : Code} (member : code ∈ claspClassCodes) : DiagramEquivalent code [] := by
  obtain ⟨certificate,included,rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp certificates_checked certificate included
  simp only [ClaspCertificate.check,Bool.and_eq_true,decide_eq_true_eq] at checked
  exact replayDiagram_sound checked.2

theorem claspClassRepresentatives_length : claspClassRepresentatives.length = 20 := by
  decide +kernel

theorem claspClassRepresentative_spec {w : BraidWord 3} (member : w ∈ claspClassRepresentatives) :
    ∃ circuit : List Edge, claspCircuitVisits w circuit = true ∧
      wellFormed (claspGaussCode w circuit) = true ∧ claspCodeWrithe (claspGaussCode w circuit) = 3 ∧
      SparseLaurent.coefficient (claspDiagramBracket w) = SparseLaurent.coefficient [(9,-1)] ∧
      DiagramEquivalent (claspGaussCode w circuit) [] := by
  obtain ⟨certificate, included, rfl⟩ := List.mem_map.mp member
  have checked := List.all_eq_true.mp certificates_checked certificate included
  simp only [ClaspCertificate.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨visits, code⟩, valid⟩, writhe⟩, raw⟩, moves⟩ := checked
  refine ⟨certificate.circuit, visits, ?_, ?_, ?_, ?_⟩
  · rw [code]
    exact valid
  · rw [code]
    exact writhe
  · rw [claspDiagramBracket_eq, ← claspBracketFast_correct, raw]
  · rw [code]
    exact replayDiagram_sound moves

/-- Normalize the bracket using the writhe from the representative's circuit. -/
theorem claspClassRepresentative_jones {w : BraidWord 3} (member : w ∈ claspClassRepresentatives) :
    ∃ circuit : List Edge, claspCircuitVisits w circuit = true ∧
      let writhe := claspCodeWrithe (claspGaussCode w circuit)
      SparseLaurent.coefficient (SparseLaurent.addShift [] (claspDiagramBracket w)
        (-3*writhe) (Khovanov.paritySign writhe)) = oneCoefficient := by
  obtain ⟨circuit, visits, _, writhe, raw, _⟩ := claspClassRepresentative_spec member
  refine ⟨circuit, visits, ?_⟩
  dsimp only
  rw [writhe]
  funext e
  simp only [coefficient_addShift, raw]
  have normalized : addShift [] [(9,-1)] (-3*3) (Khovanov.paritySign 3) = [(0,1)] := by
    decide +kernel
  rw [← coefficient_addShift, normalized]
  simp [coefficient, oneCoefficient]

end Jones.EKT
