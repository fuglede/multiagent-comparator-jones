import Proofs.EKTHopfClasp

/-! Sparse Laurent transfer for the exact four-strand clasp bracket. -/

namespace Jones.EKT

open SparseLaurent BoundaryMatchingTransfer Lean.Grind

private def basisTraceLaurent (word : BraidWord 3) (left right : Bool) : Array Polynomial :=
  let terminal := Array.ofFn fun m => loopPolynomial (Strands4.model.count m (basisClosure left right) - 1)
  word.foldr (fun c rest => Array.ofFn fun m =>
    let (loops,target) := Strands4.model.appendSmoothing m (c.index,true)
    addShift (addShift [] rest[m.val]! c.sign.exponent 1)
      (timesLoopPower rest[target.val]! loops) (-c.sign.exponent) 1) terminal

private theorem lookup (f : Fin 14 → Polynomial) (m : Fin 14) : (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem basisTraceLaurent_evaluate (a : Rat) (ha : a ≠ 0) (word : BraidWord 3)
    (left right : Bool) (m : Fin 14) :
    evaluate a (basisTraceLaurent word left right)[m.val]! = claspBasisEvaluationFrom a word left right m := by
  induction word generalizing m with
  | nil =>
    rw [basisTraceLaurent, List.foldr_nil, lookup, claspBasisEvaluationFrom_nil,
      loopPolynomial, evaluate_timesLoopPower a ha]
    simp [evaluate, Rat.zpow_zero, Rat.add_zero, Rat.mul_one]
  | cons c word ih =>
    let step := Strands4.model.appendSmoothing m (c.index,true)
    simp only [basisTraceLaurent, List.foldr_cons, lookup, claspBasisEvaluationFrom_cons]
    change evaluate a (addShift (addShift [] (basisTraceLaurent word left right)[m.val]! c.sign.exponent 1)
      (timesLoopPower (basisTraceLaurent word left right)[step.2.val]! step.1) (-c.sign.exponent) 1) = _
    rw [evaluate_addShift _ ha, evaluate_addShift _ ha, evaluate_timesLoopPower a ha, ih m, ih step.2]
    simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.intCast_one, Rat.one_mul]
    grind

/-- Compute the clasp bracket using a Laurent polynomial per boundary state. -/
def claspBracketFast (word : BraidWord 3) (x y : BracketVector) : Polynomial :=
  claspBracketFromBasis (fun left right => (basisTraceLaurent word left right)[Strands4.model.identity.val]!) x y

theorem claspBracketFast_evaluate (a : Rat) (ha : a ≠ 0) (word : BraidWord 3) (x y : BracketVector) :
    evaluate a (claspBracketFast word x y) = claspEvaluation a word x y := by
  simp only [claspBracketFast, evaluate_claspBracketFromBasis _ ha, basisTraceLaurent_evaluate _ ha,
    claspEvaluation, claspBasisEvaluation]

theorem claspBracketFast_correct (word : BraidWord 3) (x y : BracketVector) :
    coefficient (claspBracketFast word x y) = coefficient (claspBracketFor word x y) := by
  apply coefficient_eq_of_evaluations
  intro a ha
  rw [claspBracketFast_evaluate a ha, claspEvaluation_correct a ha]

end Jones.EKT
