import Proofs.EKTHopfClasp

/-! Sparse Laurent transfer for the exact four-strand clasp bracket. -/

namespace Jones.EKT

open SparseLaurent BoundaryMatchingTransfer Lean.Grind

/-- Transfer a Laurent polynomial from each of the fourteen terminal matchings. -/
def claspLaurentTransfer (word : BraidWord 3) (terminal : Array Polynomial) : Array Polynomial :=
  word.foldr (fun c rest => Array.ofFn fun m =>
    let (loops,target) := Strands4.model.appendSmoothing m (c.index,true)
    addShift (addShift [] rest[m.val]! c.sign.exponent 1)
      (timesLoopPower rest[target.val]! loops) (-c.sign.exponent) 1) terminal

private def basisTraceLaurent (word : BraidWord 3) (left right : Bool) : Array Polynomial :=
  claspLaurentTransfer word
    (Array.ofFn fun m => loopPolynomial (Strands4.model.count m (basisClosure left right) - 1))

private theorem lookup (f : Fin 14 → Polynomial) (m : Fin 14) : (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

theorem claspLaurentTransfer_cons (c : Crossing 3) (word : BraidWord 3) (tail : Array Polynomial)
    (m : Fin 14) :
    (claspLaurentTransfer (c :: word) tail)[m.val]! =
      let step := Strands4.model.appendSmoothing m (c.index,true)
      let rest := claspLaurentTransfer word tail
      addShift (addShift [] rest[m.val]! c.sign.exponent 1)
        (timesLoopPower rest[step.2.val]! step.1) (-c.sign.exponent) 1 := by
  simp only [claspLaurentTransfer, List.foldr_cons, lookup]

private theorem basisTraceLaurent_evaluate (a : Rat) (ha : a ≠ 0) (word : BraidWord 3)
    (left right : Bool) (m : Fin 14) :
    evaluate a (basisTraceLaurent word left right)[m.val]! = claspBasisEvaluationFrom a word left right m := by
  induction word generalizing m with
  | nil =>
    rw [basisTraceLaurent, claspLaurentTransfer, List.foldr_nil, lookup, claspBasisEvaluationFrom_nil,
      loopPolynomial, evaluate_timesLoopPower a ha]
    simp [evaluate, Rat.zpow_zero, Rat.add_zero, Rat.mul_one]
  | cons c word ih =>
    let step := Strands4.model.appendSmoothing m (c.index,true)
    simp only [basisTraceLaurent, claspLaurentTransfer_cons, claspBasisEvaluationFrom_cons]
    change evaluate a (addShift (addShift [] (basisTraceLaurent word left right)[m.val]! c.sign.exponent 1)
      (timesLoopPower (basisTraceLaurent word left right)[step.2.val]! step.1) (-c.sign.exponent) 1) = _
    rw [evaluate_addShift _ ha, evaluate_addShift _ ha, evaluate_timesLoopPower a ha, ih m, ih step.2]
    simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.intCast_one, Rat.one_mul]
    grind

/-- Compute the clasp bracket from a specified incoming matching. -/
def claspBracketFastFrom (word : BraidWord 3) (x y : BracketVector) (m : Fin 14) : Polynomial :=
  claspBracketFromBasis (fun left right => (basisTraceLaurent word left right)[m.val]!) x y

theorem evaluate_claspBracketFastFrom (a : Rat) (ha : a ≠ 0) (word : BraidWord 3)
    (x y : BracketVector) (m : Fin 14) :
    evaluate a (claspBracketFastFrom word x y m) =
      claspBasisEvaluationFrom a word false false m * evaluate a x.through * evaluate a y.through +
      claspBasisEvaluationFrom a word false true m * evaluate a x.through * evaluate a y.capCup +
      claspBasisEvaluationFrom a word true false m * evaluate a x.capCup * evaluate a y.through +
      claspBasisEvaluationFrom a word true true m * evaluate a x.capCup * evaluate a y.capCup := by
  simp only [claspBracketFastFrom, evaluate_claspBracketFromBasis _ ha, basisTraceLaurent_evaluate _ ha]

/-- Compute the clasp bracket using a Laurent polynomial per boundary state. -/
def claspBracketFast (word : BraidWord 3) (x y : BracketVector) : Polynomial :=
  claspBracketFastFrom word x y Strands4.model.identity

theorem claspBracketFast_evaluate (a : Rat) (ha : a ≠ 0) (word : BraidWord 3) (x y : BracketVector) :
    evaluate a (claspBracketFast word x y) = claspEvaluation a word x y := by
  simp only [claspBracketFast, evaluate_claspBracketFastFrom _ ha,
    claspEvaluation, claspBasisEvaluation]

theorem claspBracketFast_correct (word : BraidWord 3) (x y : BracketVector) :
    coefficient (claspBracketFast word x y) = coefficient (claspBracketFor word x y) := by
  apply coefficient_eq_of_evaluations
  intro a ha
  rw [claspBracketFast_evaluate a ha, claspEvaluation_correct a ha]

end Jones.EKT
