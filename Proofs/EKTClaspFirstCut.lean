import Proofs.EKTClaspOrientedTwists
import Proofs.EKTClaspClassReduction
import Proofs.EKTClaspTraversal
import Proofs.BraidRightReversing

/-! Three distinct twist gaps at the first cut of the EKT clasp. -/

namespace Jones.EKT

open SparseLaurent

abbrev ClaspGapOrder := Fin 3 × Fin 3 × Fin 3

def firstCutGapOrders : List ClaspGapOrder :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def firstCutClasp (order : ClaspGapOrder) : TripleTwistClasp :=
  let (i,j,k) := order
  ⟨[],[],[],claspWord,i,j,k,tangleFiveOneTwo,mirrorBracket tangleFiveOneTwo⟩

private def candidateSigns (gap : Fin 3) : List Sign :=
  if gap = 0 then List.replicate 5 .negative else if gap = 1 then [.negative] else [.positive]

/-- The expected net twists, read in order of insertion. -/
def firstCutCandidateTriple (order : ClaspGapOrder) : Int × Int × Int :=
  let (i,j,k) := order
  (twistWrithe (candidateSigns i),twistWrithe (candidateSigns j),twistWrithe (candidateSigns k))

def firstCutCandidate (order : ClaspGapOrder) : BraidWord 3 :=
  let (i,j,k) := order
  (firstCutClasp order).word (candidateSigns i) (candidateSigns j) (candidateSigns k)

def firstCutCandidateDirections (order : ClaspGapOrder) : ClaspDirections :=
  let top := claspPairedDirections true true
  if claspEndsPair (orientClaspWord (firstCutCandidate order) top).2 then top
  else claspPairedDirections true false

-- Indices into the independently checked planar representatives, in gap order.
private def firstCutRepresentativeIndex (order : ClaspGapOrder) : Nat :=
  if order == (0,1,2) then 2
  else if order == (0,2,1) || order == (2,0,1) then 4
  else if order == (1,0,2) || order == (1,2,0) then 16
  else 17

private def firstCutRepresentativeCheck (order : ClaspGapOrder) : Bool :=
  match claspClassRepresentatives[firstCutRepresentativeIndex order]? with
  | none => false
  | some word => SignedArtin.rightReverseWalkCheck (firstCutCandidate order) word 512

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem firstCutRepresentativeChecks : firstCutGapOrders.all firstCutRepresentativeCheck = true := by
  decide +kernel

/-- The open clasp word of each candidate is Artin equivalent to a representative
with a checked planar Reidemeister certificate. -/
theorem firstCutCandidate_equivalent_representative (order : ClaspGapOrder) (member : order ∈ firstCutGapOrders) :
    ∃ word ∈ claspClassRepresentatives, SignedArtin.Equivalent (firstCutCandidate order) word := by
  have check := List.all_eq_true.mp firstCutRepresentativeChecks order member
  cases h : claspClassRepresentatives[firstCutRepresentativeIndex order]? with
  | none => simp [firstCutRepresentativeCheck,h] at check
  | some word =>
    refine ⟨word, List.mem_of_getElem? h, SignedArtin.rightReverseWalkCheck_sound (fuel := 512) ?_⟩
    simpa [firstCutRepresentativeCheck,h] using check

private def firstCutCandidateCheck (order : ClaspGapOrder) : Bool :=
  let word := firstCutCandidate order
  let top := firstCutCandidateDirections order
  decide (claspEndsPair top ∧ claspEndsPair (orientClaspWord word top).2) &&
    claspCircuitVisits word (claspCircuit word) &&
      orientedClaspWrithe word top == 3

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem firstCutCandidateChecks : firstCutGapOrders.all firstCutCandidateCheck = true := by
  decide +kernel

/-- Each of the six candidate diagrams has a single circuit and oriented Jones polynomial one. -/
theorem firstCutCandidate_unit (order : ClaspGapOrder) (member : order ∈ firstCutGapOrders) :
    let word := firstCutCandidate order
    let top := firstCutCandidateDirections order
    claspEndsPair top ∧ claspEndsPair (orientClaspWord word top).2 ∧
      claspCircuitVisits word (claspCircuit word) = true ∧
      orientedClaspJones word top = oneCoefficient := by
  have check := List.all_eq_true.mp firstCutCandidateChecks order member
  simp only [firstCutCandidateCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨⟨ht,hb⟩,visits⟩,writhe⟩ := check
  refine ⟨ht,hb,visits,?_⟩
  obtain ⟨representative, represented, equivalent⟩ := firstCutCandidate_equivalent_representative order member
  obtain ⟨_, _, _, _, raw, _⟩ := claspClassRepresentative_spec represented
  have bracket := claspBracketFor_eq_of_artin equivalent tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  rw [← claspDiagramBracket_eq, ← claspDiagramBracket_eq, raw] at bracket
  rw [orientedClaspJones, writhe]
  funext e
  simp only [coefficient_addShift, bracket]
  have normalized : addShift [] [(9,-1)] (-3*3) (Khovanov.paritySign 3) = [(0,1)] := by
    decide +kernel
  rw [← coefficient_addShift, normalized]
  simp [coefficient, oneCoefficient]

end Jones.EKT
