import Proofs.EKTClaspUnknotReduction
import Proofs.EKTClaspTraversal
import Proofs.GaussReidemeisterEquivalence

/-! Circuit, bracket, and diagram checks for the clasp certificates. -/

namespace Jones.EKT

open DirectedCutComponents ResolutionComponents GaussReidemeister

structure ClaspCertificate where
  signedWord : List Int
  ports : List Nat
  visits : List Nat
  edits : List DiagramEdit

def ClaspCertificate.word (certificate : ClaspCertificate) : BraidWord 3 :=
  certificate.signedWord.map fun n =>
    ⟨Fin.ofNat 3 (n.natAbs-1), if n < 0 then .negative else .positive⟩

-- A port number packs its row and its index within that row.
def ClaspCertificate.circuit (certificate : ClaspCertificate) : List Edge :=
  let ports := certificate.ports.map fun n => (n/32,n%32)
  ports.zip (ports.drop 1 ++ ports.take 1)

-- The low bits of a visit encode the overpass flag and the crossing sign.
def ClaspCertificate.code (certificate : ClaspCertificate) : Code :=
  certificate.visits.map fun n => ⟨n/4,n%4 ≥ 2,n%2 == 1⟩

/-- Count one signed visit at each crossing of an oriented Gauss code. -/
def claspCodeWrithe (code : Code) : Int :=
  (code.filterMap fun e => if e.over then some (if e.positive then 1 else -1) else none).sum

def ClaspCertificate.check (certificate : ClaspCertificate) : Bool :=
  let w := certificate.word
  let code := certificate.code
  claspCircuitVisits w certificate.circuit &&
    decide (claspGaussCode w certificate.circuit = code) &&
    wellFormed code && claspCodeWrithe code == 3 &&
    claspBracketFast w tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) == [(9,-1)] &&
    decide (replayDiagram code certificate.edits = some [])

theorem ClaspCertificate.certify (certificate : ClaspCertificate)
    (visits : claspCircuitVisits certificate.word certificate.circuit = true)
    (code : claspGaussCode certificate.word certificate.circuit = certificate.code)
    (valid : wellFormed certificate.code = true)
    (writhe : claspCodeWrithe certificate.code = 3)
    (raw : claspBracketFast certificate.word tangleFiveOneTwo
      (mirrorBracket tangleFiveOneTwo) = [(9,-1)])
    (moves : replayDiagram certificate.code certificate.edits = some []) :
    certificate.check = true := by
  simp [ClaspCertificate.check, visits, code, valid, writhe, raw, moves]

end Jones.EKT
