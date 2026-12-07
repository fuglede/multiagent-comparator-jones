import Proofs.GaussBraidClosure
import Proofs.GaussReidemeisterRelabel
import Proofs.BraidMarkovReplay

/-! Compare the endpoints of a planar move and a certified braid replay. -/

namespace Jones.GaussReidemeister

/-- A braid replay whose target code agrees with the result of a planar move. -/
structure BraidDiagramLift (source : Braid) (labels : List Nat) (move : Move)
    (removedStrands removedCrossings : Nat) where
  target : Braid
  targetLabels : List Nat
  markov : MarkovEquivalent source target
  width : target.gaps+removedStrands = source.gaps
  length : target.word.length+removedCrossings = source.word.length
  sourceCode : Code
  editedCode : Code
  targetCode : Code
  sourceRead : braidCode source labels = some sourceCode
  changed : move.apply sourceCode = some editedCode
  targetRead : braidCode target targetLabels = some targetCode
  matched : cyclicLabelMatch editedCode targetCode = true

/-- Read the target and verify its size and its agreement with the planar move. -/
def BraidDiagramLift.checkEndpoint {source : Braid} {labels : List Nat} {move : Move}
    (removedStrands removedCrossings : Nat) (start : { g // braidCode source labels = some g })
    (edited : { g // move.apply start.val = some g }) (kept : List Nat)
    (target : { b // MarkovEquivalent source b }) :
    Option (BraidDiagramLift source labels move removedStrands removedCrossings) := do
  let stop ← (braidCode target.val kept).attach
  if check : target.val.gaps+removedStrands = source.gaps ∧
      target.val.word.length+removedCrossings = source.word.length ∧
      cyclicLabelMatch edited.val stop.val = true then
    some ⟨target.val,kept,target.property,check.1,check.2.1,start.val,edited.val,stop.val,
      start.property,edited.property,stop.property,check.2.2⟩
  else none

end Jones.GaussReidemeister
