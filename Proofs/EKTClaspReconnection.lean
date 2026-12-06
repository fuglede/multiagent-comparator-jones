import Proofs.EKTLinkDiagram

/-!
# Single-crossing reconnections in the EKT Hopf clasp

The two tangle boxes stay fixed. A crossing can be inserted along
parallel oriented strands in any of the nine cuts of the clasp.
The exact bracket-parameter-two evaluation excludes unit Jones for
both signs at every such site in the diagram model.
-/

namespace Jones.EKT

open SparseLaurent

abbrev ClaspCut := Fin 9

private abbrev Directions := Fin 4 → Bool

private def initial : Directions := fun j => j.val % 2 == 0

private def orientStep (state : Int × Directions) (c : Crossing 3) : Int × Directions :=
  let (w,d) := state
  let left := c.index.castSucc
  let right := c.index.succ
  (w + if d left = d right then c.sign.exponent else -c.sign.exponent,
   fun j => if j = left then d right else if j = right then d left else d j)

private def orientation (w : BraidWord 3) : Int × Directions := w.foldl orientStep (0,initial)

/-- A crossing insertion has oriented deletion when its two strands
point the same way at the cut. -/
def parallelAt (cut : ClaspCut) (gap : Fin 3) : Bool :=
  let d := (orientation (claspWord.take cut.val)).2
  d gap.castSucc == d gap.succ

def claspInsertion (cut : ClaspCut) (gap : Fin 3) (sign : Sign) : BraidWord 3 :=
  claspWord.take cut.val ++ ⟨gap,sign⟩ :: claspWord.drop cut.val

def parallelSites : List (ClaspCut × Fin 3) := (List.finRange 9).flatMap fun cut =>
  ((List.finRange 3).filter (parallelAt cut)).map fun gap => (cut,gap)

theorem parallelSites_count : parallelSites.length = 12 := by decide +kernel

theorem parallel_insertion_orientation (cut : ClaspCut) (gap : Fin 3) (sign : Sign) :
    parallelAt cut gap = true → (orientation (claspInsertion cut gap sign)).1 = sign.exponent ∧
      ∀ j : Fin 4, (orientation (claspInsertion cut gap sign)).2 j = initial j := by
  revert cut gap
  cases sign <;> decide +kernel

private def reconnectionWrithe (cut : ClaspCut) (gap : Fin 3) (sign : Sign) : Int :=
  ll₂Writhe + (orientation (claspInsertion cut gap sign)).1 - (orientation claspWord).1

/-- The clasp pairing for the two checked tangle vectors, normalized
by the new oriented writhe. -/
def reconnectionPolynomial (cut : ClaspCut) (gap : Fin 3) (sign : Sign) : Polynomial :=
  let writhe := reconnectionWrithe cut gap sign
  let bracket := claspBracketFor (claspInsertion cut gap sign) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  addShift [] bracket (-3*writhe) (Khovanov.paritySign writhe)

def reconnectionAtTwo (cut : ClaspCut) (gap : Fin 3) (sign : Sign) : Rat :=
  let writhe := reconnectionWrithe cut gap sign
  (Khovanov.paritySign writhe : Rat) * (2 : Rat)^(-3*writhe) *
    claspEvaluation 2 (claspInsertion cut gap sign) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)

theorem reconnectionAtTwo_correct (cut : ClaspCut) (gap : Fin 3) (sign : Sign) :
    reconnectionAtTwo cut gap sign = evaluate 2 (reconnectionPolynomial cut gap sign) := by
  have nonzero : (2 : Rat) ≠ 0 := by decide
  rw [reconnectionAtTwo, reconnectionPolynomial, evaluate_addShift _ nonzero,
    claspEvaluation_correct _ nonzero]
  simp only [show evaluate 2 [] = 0 from rfl, Rat.zero_add, Rat.mul_assoc]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem parallel_reconnection_value_at_two (cut : ClaspCut) (gap : Fin 3) (sign : Sign) :
    parallelAt cut gap = true →
      reconnectionAtTwo cut gap sign = match sign with
      | .positive => -247027877809567287599 / 1099511627776
      | .negative => -247027878904783948079 / 4294967296 := by
  revert cut gap
  cases sign <;> decide +kernel

/-- Every allowed single crossing insertion in the stated clasp has a nonunit Jones polynomial. -/
theorem parallel_reconnection_nonunit (cut : ClaspCut) (gap : Fin 3) (sign : Sign)
    (parallel : parallelAt cut gap = true) :
    coefficient (reconnectionPolynomial cut gap sign) ≠ oneCoefficient := by
  intro unit
  have same : coefficient (reconnectionPolynomial cut gap sign) = coefficient [(0,1)] := by
    rw [unit]
    funext e
    simp [coefficient, oneCoefficient]
  have value := evaluate_congr 2 (congrFun same)
  rw [← reconnectionAtTwo_correct] at value
  have one : evaluate 2 [(0,1)] = 1 := by simp [evaluate, Rat.zpow_zero, Rat.add_zero]
  rw [parallel_reconnection_value_at_two cut gap sign parallel, one] at value
  cases sign
  · exact (by decide +kernel : (-247027877809567287599 / 1099511627776 : Rat) ≠ 1) value
  · exact (by decide +kernel : (-247027878904783948079 / 4294967296 : Rat) ≠ 1) value

end Jones.EKT
