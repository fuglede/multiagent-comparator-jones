import Proofs.TwoPassTraceRecurrence
import Proofs.ExactJonesEvaluator
import Proofs.SparseLaurentEvaluation
import Proofs.JonesStabilization
import Proofs.JonesCyclicInvariance
import Proofs.DoubledPasses

/-!
# Exact rational Jones evaluation of a two-pass braid
-/

namespace Jones.TwoPassTrace

open SparseLaurent ExactEvaluator StabilizationSmoothing AdjacentProjection

/-- Loop factor at a rational bracket parameter. -/
def loopValue (a : Rat) : Rat := -(a^(2 : Int)) - a^(-2 : Int)

/-- The monomial weight of one chosen smoothing. -/
def smoothingWeight (a : Rat) (s : Sign) (cap : Bool) : Rat :=
  a ^ (if cap then -s.exponent else s.exponent)

private def evaluateState (a : Rat) (state : Rows n × Int) : WeightedRows n :=
  (state.1, a ^ state.2)

/-- One pass through the generators in increasing order. -/
def ascending (signs : Fin n → Sign) : BraidWord n := signedWord signs (List.finRange n)

private theorem ascending_extend (signs : Fin (n+1) → Sign) :
    ascending signs = (ascending (lowerBits signs)).map Crossing.widen ++ [⟨Fin.last n,signs (Fin.last n)⟩] := by
  simp only [ascending,signedWord,List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rfl

private theorem passStates_eq (a : Rat) (ha : a ≠ 0) (n : Nat) (signs : Fin n → Sign) :
    passStates n (fun i => smoothingWeight a (signs i)) = (bracketStates (ascending signs)).map (evaluateState a) := by
  induction n with
  | zero =>
    simp [passStates,ascending,signedWord,bracketStates,evaluateState]
  | succ n ih =>
    have small := ih (lowerBits signs)
    change passStates n (lowerBits (fun i => smoothingWeight a (signs i))) =
      (bracketStates (ascending (lowerBits signs))).map (evaluateState a) at small
    rw [ascending_extend,bracketStates_append,bracketStates_widen]
    simp only [bracketStates,List.flatMap_nil,List.flatMap_cons,List.append_nil,
      Int.zero_add,Int.zero_sub,List.map_append,passStates,extendStates,small,List.map_map,Function.comp_def]
    congr 1 <;> apply List.map_congr_left <;> intro st _
    all_goals
      obtain ⟨rows,shift⟩ := st
      simp only [extendState,evaluateState,extendRows,smoothingWeight,route,
        Bool.false_eq_true,ite_false,ite_true, Rat.zpow_add ha]

private theorem sum_flatMap (xs : List α) (f : α → List Rat) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]

private theorem weightSum_append_word (a : Rat) (ha : a ≠ 0) (u v : BraidWord n) :
    weightSum (loopValue a) ((bracketStates u).map (evaluateState a))
      ((bracketStates v).map (evaluateState a)) =
    ((bracketStates (u ++ v)).map (fun (rows,s) =>
      a ^ s * loopValue a ^ (componentCount rows - 1))).sum := by
  rw [bracketStates_append,List.map_flatMap,sum_flatMap]
  change (((bracketStates v).map (evaluateState a)).map (fun y =>
     (((bracketStates u).map (evaluateState a)).map (fun x =>
       x.2 * y.2 * loopValue a ^ (componentCount (x.1 ++ y.1) - 1))).sum)).sum = _
  simp only [List.map_map,Function.comp_def,evaluateState,Rat.zpow_add ha]

private theorem evaluate_timesLoop (a : Rat) (ha : a ≠ 0) (p : Polynomial) :
    evaluate a (timesLoop p) = loopValue a * evaluate a p := by
  rw [timesLoop,evaluate_addShift _ ha,evaluate_addShift _ ha]
  simp only [show evaluate a [] = 0 from rfl,Rat.zero_add,Rat.intCast_neg,Rat.intCast_one,loopValue]
  grind

private theorem evaluate_loopPolynomial (a : Rat) (ha : a ≠ 0) (m : Nat) :
    evaluate a (loopPolynomial m) = loopValue a ^ m := by
  induction m with
  | zero => simp [loopPolynomial,timesLoopPower,evaluate,Rat.mul_one,Rat.add_zero]
  | succ m ih =>
    change evaluate a (timesLoop (loopPolynomial m)) = _
    rw [evaluate_timesLoop a ha,ih,Rat.pow_succ,Rat.mul_comm]

private def addState (p : Polynomial) (state : Rows n × Int) : Polynomial :=
  addShift p (loopPolynomial (componentCount state.1 - 1)) state.2 1

private theorem evaluate_fold (a : Rat) (ha : a ≠ 0) (states : List (Rows n × Int)) (p : Polynomial) :
    evaluate a (states.foldl addState p) =
      evaluate a p + (states.map (fun (rows,s) => a ^ s * loopValue a ^ (componentCount rows - 1))).sum := by
  induction states generalizing p with
  | nil => simp [Rat.add_zero]
  | cons state tail ih =>
    obtain ⟨rows,s⟩ := state
    simp only [List.foldl_cons,ih,addState,evaluate_addShift _ ha,evaluate_loopPolynomial _ ha,
      List.map_cons,List.sum_cons,Rat.intCast_one,Rat.one_mul]
    exact Rat.add_assoc ..

/-- The writhe factor that converts the bracket to the Jones polynomial. -/
def normalize (a : Rat) (word : BraidWord n) : Rat :=
  (Khovanov.paritySign (Khovanov.writhe word) : Rat) * a ^ (-3 * Khovanov.writhe word)

/-- Evaluate the reference Laurent polynomial by the normalized bracket state sum. -/
theorem evaluate_reference (a : Rat) (ha : a ≠ 0) (w : BraidWord n) :
    evaluate a (referencePolynomial ⟨n,w⟩) =
      normalize a w * ((bracketStates w).map (fun (rows,s) =>
        a ^ s * loopValue a ^ (componentCount rows - 1))).sum := by
  change evaluate a (addShift [] ((bracketStates w).foldl addState [])
    (-3 * Khovanov.writhe w) (Khovanov.paritySign (Khovanov.writhe w))) = _
  rw [evaluate_addShift _ ha,evaluate_fold _ ha]
  simp only [normalize,show evaluate a [] = 0 from rfl,Rat.zero_add]

/-- Evaluate the normalized Jones polynomial of two increasing
passes by the linear trace recurrence. -/
def evaluateTwoPass (a : Rat) (first last : Fin n → Sign) : Rat :=
  normalize a (ascending first ++ ascending last) *
    (trace (loopValue a) n (fun i => smoothingWeight a (first i))
      (fun i => smoothingWeight a (last i))).1

/-- The efficient trace evaluates the defining Jones coefficients
at every nonzero rational bracket parameter. -/
theorem evaluateTwoPass_correct (a : Rat) (ha : a ≠ 0) (first last : Fin n → Sign) :
    evaluateTwoPass a first last =
      evaluate a (referencePolynomial ⟨n,ascending first ++ ascending last⟩) := by
  rw [evaluate_reference a ha]
  simp only [evaluateTwoPass,trace_correct,fullSum,passStates_eq a ha,
    weightSum_append_word a ha]

/-- A unit-Jones two-pass braid gives trace value one after normalization. -/
theorem evaluateTwoPass_unit (a : Rat) (ha : a ≠ 0) (first last : Fin n → Sign)
    (unit : jonesCoefficient ⟨n,ascending first ++ ascending last⟩ = oneCoefficient) :
    evaluateTwoPass a first last = 1 := by
  rw [evaluateTwoPass_correct a ha]
  have equal : coefficient (referencePolynomial ⟨n,ascending first ++ ascending last⟩) =
      coefficient [(0,1)] := by
    funext e
    rw [referencePolynomial_correct,unit]
    simp [oneCoefficient,coefficient]
  rw [evaluate_congr a (congrFun equal)]
  simp [evaluate,Rat.add_zero,Rat.mul_one]

end Jones.TwoPassTrace
