import Proofs.EKTClaspPowerScreen
import Proofs.EKTClaspReconnection
import Lean.Elab.Tactic

/-!
# Three signed crossings inserted in the EKT clasp

For each middle cut, the left insertions give sparse rows and the
right insertions give suffix vectors. The integer test checks their
pairings through each possible middle crossing.
-/

namespace Jones.EKT

open SparseLaurent

private def segment (p q : ClaspCut) : BraidWord 3 :=
  (claspWord.drop p.val).take (q.val-p.val)

private def leftWord (p q : ClaspCut) (left : Crossing 3) : BraidWord 3 :=
  claspWord.take p.val ++ (left :: segment p q)

private def suffix (q r : ClaspCut) (right : Crossing 3) : BraidWord 3 :=
  segment q r ++ (right :: claspWord.drop r.val)

/-- Insert one signed crossing at each of the three indicated cuts. -/
def claspInsertThreeCrossings (p q r : ClaspCut) (left middle right : Crossing 3) : BraidWord 3 :=
  leftWord p q left ++ (middle :: suffix q r right)

private def possibleCrossings : List (Crossing 3) :=
  (List.finRange 3).flatMap fun i => [⟨i,.positive⟩,⟨i,.negative⟩]

private theorem mem_possibleCrossings (c : Crossing 3) : c ∈ possibleCrossings := by
  obtain ⟨i,s⟩ := c
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange i,by cases s <;> simp⟩

private def leftRows (q : ClaspCut) : List ScaledClaspRow :=
  ((List.finRange 9).filter fun p => p.val ≤ q.val).flatMap fun p =>
    possibleCrossings.map fun left => scaledClaspPrefix (leftWord p q left)

private def rightVectors (q : ClaspCut) : List (Array Int) :=
  ((List.finRange 9).filter fun r => q.val ≤ r.val).flatMap fun r =>
    possibleCrossings.map fun right => scaledClaspVector (suffix q r right)

private def advanceRows (rows : List ScaledClaspRow) : List ScaledClaspRow :=
  possibleCrossings.flatMap fun c => rows.map (scaledClaspAdvance · c)

private def checkMiddle (q : ClaspCut) : Bool :=
  let tails := rightVectors q
  (advanceRows (leftRows q)).all fun row => tails.all fun tail => !hasDyadicMagnitude (row.evaluate tail)

private theorem checkMiddle_sound (p q r : ClaspCut) (before : p.val ≤ q.val) (after : q.val ≤ r.val)
    (left middle right : Crossing 3) (checked : checkMiddle q = true) :
    claspAtTwoDyadic (claspInsertThreeCrossings p q r left middle right) = false := by
  let row := scaledClaspPrefix (leftWord p q left)
  let tail := scaledClaspVector (suffix q r right)
  have hr : row ∈ leftRows q :=
    List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_finRange p,decide_eq_true before⟩,
      List.mem_map_of_mem (mem_possibleCrossings left)⟩
  have ht : tail ∈ rightVectors q :=
    List.mem_flatMap.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_finRange r,decide_eq_true after⟩,
      List.mem_map_of_mem (mem_possibleCrossings right)⟩
  have hr' : scaledClaspAdvance row middle ∈ advanceRows (leftRows q) :=
    List.mem_flatMap.mpr ⟨middle,mem_possibleCrossings middle,List.mem_map_of_mem hr⟩
  have rowChecked := List.all_eq_true.mp checked (scaledClaspAdvance row middle) hr'
  have success := List.all_eq_true.mp rowChecked tail ht
  change (!hasDyadicMagnitude ((scaledClaspAdvance row middle).evaluate tail)) = true at success
  have rejects : hasDyadicMagnitude ((scaledClaspAdvance row middle).evaluate tail) = false := by
    cases h : hasDyadicMagnitude ((scaledClaspAdvance row middle).evaluate tail) <;> simp_all
  have exactValue := scaledClaspPrefix_evaluate (leftWord p q left) (middle :: suffix q r right)
  change row.evaluate (scaledClaspStep middle tail) =
    scaledSignedClaspAtTwo (claspInsertThreeCrossings p q r left middle right) at exactValue
  rw [← scaledClaspAdvance_evaluate] at exactValue
  simpa only [claspAtTwoDyadic, exactValue] using rejects

open Lean Elab Tactic in
/-- Compute the cache with the evaluator and use reflexivity to make the
kernel check each proposed table before checking the pairings. -/
local elab "check_clasp_middle " cut:term : tactic => withMainContext do
  let q ← elabTerm cut (some (toTypeExpr ClaspCut))
  let left := mkApp (mkConst ``leftRows) q
  let tails := mkApp (mkConst ``rightVectors) q
  let leftValues ← unsafe Meta.evalExpr (List ScaledClaspRow) (toTypeExpr (List ScaledClaspRow)) left
  let leftLiteral := toExpr leftValues
  let rows := mkApp (mkConst ``advanceRows) leftLiteral
  let rowValues ← unsafe Meta.evalExpr (List ScaledClaspRow) (toTypeExpr (List ScaledClaspRow)) rows
  let tailValues ← unsafe Meta.evalExpr (List (Array Int)) (toTypeExpr (List (Array Int))) tails
  let rowLiteral := toExpr rowValues
  let tailLiteral := toExpr tailValues
  let leftName := mkIdent `leftCertified
  let rowName := mkIdent `rowsCertified
  let tailName := mkIdent `tailsCertified
  let (_, g) ← (← getMainGoal).note leftName.getId (← Meta.mkEqRefl leftLiteral)
    (some (← Meta.mkEq left leftLiteral))
  let (_, g) ← g.note rowName.getId (← Meta.mkEqRefl rowLiteral)
    (some (← Meta.mkEq rows rowLiteral))
  let (_, g) ← g.note tailName.getId (← Meta.mkEqRefl tailLiteral) (some (← Meta.mkEq tails tailLiteral))
  replaceMainGoal [g]
  evalTactic (← `(tactic| unfold checkMiddle; rw [($leftName:ident), ($rowName:ident), ($tailName:ident)]; decide +kernel))

private def middleCount (q : ClaspCut) : Nat :=
  possibleCrossings.length * (leftRows q).length * (rightVectors q).length

theorem clasp_three_crossing_placements_count : ((List.finRange 9).map middleCount).sum = 35640 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem check_every_middle : ∀ q : ClaspCut, checkMiddle q = true := by
  intro q
  have cases : ∀ q : ClaspCut, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by
    decide +kernel
  rcases cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_clasp_middle 0
  · check_clasp_middle 1
  · check_clasp_middle 2
  · check_clasp_middle 3
  · check_clasp_middle 4
  · check_clasp_middle 5
  · check_clasp_middle 6
  · check_clasp_middle 7
  · check_clasp_middle 8

/-- With the two tangle boxes fixed, three individual crossing insertions
have nonunit Jones under every writhe normalization. -/
theorem clasp_three_crossings_nonunit (p q r : ClaspCut) (before : p.val ≤ q.val) (after : q.val ≤ r.val)
    (left middle right : Crossing 3) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor (claspInsertThreeCrossings p q r left middle right)
      tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) (-3*writhe) (Khovanov.paritySign writhe)) ≠ oneCoefficient :=
  clasp_nonunit_of_not_dyadic _ (checkMiddle_sound p q r before after left middle right (check_every_middle q)) writhe

end Jones.EKT
