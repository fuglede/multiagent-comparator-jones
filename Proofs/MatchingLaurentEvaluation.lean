import Proofs.BoundaryMatchingTransfer
import Proofs.TwoPassJonesEvaluation
import Proofs.SparseLaurentSeparation

/-!
# Exact Laurent evaluation from a checked matching model

The backward transfer combines terms with the same boundary matching.
Each state carries a sparse Laurent polynomial, so the resulting Jones
polynomial is computed without a separate transfer for each exponent.
-/

namespace Jones.BoundaryMatchingTransfer

open SparseLaurent ExactEvaluator

private def smoothingStates : BraidWord n → List (List (Smoothing n) × Int)
  | [] => [([], 0)]
  | c :: w => (smoothingStates w).flatMap fun (rs, e) =>
      [((c.index,false) :: rs, e + c.sign.exponent),
       ((c.index,true) :: rs, e - c.sign.exponent)]

private theorem bracketStates_eq (w : BraidWord n) :
    bracketStates w = (smoothingStates w).map fun (rs,e) => (smoothingRows rs,e) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [bracketStates, ih, smoothingStates, List.flatMap_map, List.map_flatMap]
    rfl

private theorem count_pos (model : Model n M) (positive : ∀ m, 0 < model.closes m)
    (m : M) (ss : List (Smoothing n)) : 0 < model.count m ss := by
  induction ss generalizing m with
  | nil => exact positive m
  | cons s ss ih =>
    exact Nat.lt_of_lt_of_le (ih (model.appendSmoothing m s).2) (Nat.le_add_left _ _)

private def stateValue (model : Model n M) (a : Rat) (m : M)
    (state : List (Smoothing n) × Int) : Rat :=
  a ^ state.2 * TwoPassTrace.loopValue a ^ (model.count m state.1 - 1)

/-- Sum the bracket weights of the remaining word in a matching model. -/
def weightedSum (model : Model n M) (a : Rat) (m : M) (w : BraidWord n) : Rat :=
  ((smoothingStates w).map (stateValue model a m)).sum

@[simp] theorem weightedSum_nil (model : Model n M) (a : Rat) (m : M) :
    weightedSum model a m [] = TwoPassTrace.loopValue a ^ (model.closes m-1) := by
  simp [weightedSum,smoothingStates,stateValue,Model.count,Rat.zpow_zero,Rat.one_mul,Rat.add_zero]

private theorem stateValue_vertical (model : Model n M) (a : Rat) (ha : a ≠ 0)
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (m : M) (c : Crossing n) (rs : List (Smoothing n)) (e : Int) :
    stateValue model a m ((c.index,false) :: rs, e + c.sign.exponent) =
      a ^ c.sign.exponent * stateValue model a m (rs,e) := by
  simp only [stateValue, Model.count, vertical, Nat.zero_add, Rat.zpow_add ha]
  grind

private theorem stateValue_cap (model : Model n M) (a : Rat) (ha : a ≠ 0)
    (positive : ∀ m, 0 < model.closes m)
    (m : M) (c : Crossing n) (rs : List (Smoothing n)) (e : Int) :
    stateValue model a m ((c.index,true) :: rs, e - c.sign.exponent) =
      let (loops,target) := model.appendSmoothing m (c.index,true)
      a ^ (-c.sign.exponent) * TwoPassTrace.loopValue a ^ loops *
        stateValue model a target (rs,e) := by
  let step := model.appendSmoothing m (c.index,true)
  have nonempty := count_pos model positive step.2 rs
  have split : step.1 + model.count step.2 rs - 1 = step.1 + (model.count step.2 rs - 1) := by
    omega
  change a ^ (e - c.sign.exponent) *
      TwoPassTrace.loopValue a ^ (step.1 + model.count step.2 rs - 1) = _
  rw [Int.sub_eq_add_neg, Rat.zpow_add ha, split, Lean.Grind.Semiring.pow_add]
  unfold stateValue
  grind

/-- Taking the first two smoothing choices separately gives the backward
evaluation recurrence. -/
theorem weightedSum_cons (model : Model n M) (a : Rat) (ha : a ≠ 0)
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (positive : ∀ m, 0 < model.closes m)
    (m : M) (c : Crossing n) (w : BraidWord n) :
    weightedSum model a m (c :: w) =
      let (loops,target) := model.appendSmoothing m (c.index,true)
      a ^ c.sign.exponent * weightedSum model a m w +
        a ^ (-c.sign.exponent) * TwoPassTrace.loopValue a ^ loops * weightedSum model a target w := by
  simp only [weightedSum, smoothingStates, List.map_flatMap]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero, Rat.add_zero]
  | cons state states ih =>
    obtain ⟨rs,e⟩ := state
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, stateValue_vertical model a ha vertical, stateValue_cap model a ha positive] at ih ⊢
    grind

/-- Evaluation commutes with repeated multiplication by the loop factor. -/
theorem evaluate_timesLoopPower (a : Rat) (ha : a ≠ 0) (p : Polynomial) (loops : Nat) :
    evaluate a (timesLoopPower p loops) = TwoPassTrace.loopValue a ^ loops * evaluate a p := by
  induction loops with
  | zero => simp [timesLoopPower, Rat.pow_zero, Rat.one_mul]
  | succ k ih =>
    rw [timesLoopPower, timesLoop, evaluate_addShift _ ha, evaluate_addShift _ ha, ih,
      Rat.pow_succ]
    simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.intCast_neg, Rat.intCast_one,
      TwoPassTrace.loopValue]
    grind

private def transfer (model : Model n (Fin size)) (c : Crossing n)
    (tail : Array Polynomial) : Array Polynomial :=
  Array.ofFn fun m =>
    let (loops,target) := model.appendSmoothing m (c.index,true)
    addShift (addShift [] tail[m.val]! c.sign.exponent 1)
      (timesLoopPower tail[target.val]! loops) (-c.sign.exponent) 1

private def trace (model : Model n (Fin size)) (w : BraidWord n) : Array Polynomial :=
  w.foldr (transfer model) (Array.ofFn fun m => loopPolynomial (model.closes m - 1))

private theorem lookup_ofFn (f : Fin size → Polynomial) (m : Fin size) :
    (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem evaluate_trace (model : Model n (Fin size)) (a : Rat) (ha : a ≠ 0)
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (positive : ∀ m, 0 < model.closes m) (m : Fin size) (w : BraidWord n) :
    evaluate a (trace model w)[m.val]! = weightedSum model a m w := by
  induction w generalizing m with
  | nil =>
    rw [trace, List.foldr_nil, lookup_ofFn, loopPolynomial, evaluate_timesLoopPower a ha]
    simp [weightedSum, smoothingStates, stateValue, Model.count, evaluate,
      Rat.zpow_zero, Rat.one_mul, Rat.mul_one, Rat.add_zero]
  | cons c w ih =>
    simp only [trace, List.foldr_cons, transfer, lookup_ofFn]
    let step := model.appendSmoothing m (c.index,true)
    change evaluate a (addShift (addShift [] (trace model w)[m.val]! c.sign.exponent 1)
      (timesLoopPower (trace model w)[step.2.val]! step.1) (-c.sign.exponent) 1) = _
    rw [evaluate_addShift _ ha, evaluate_addShift _ ha, evaluate_timesLoopPower a ha,
      ih, ih, weightedSum_cons model a ha vertical positive]
    simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.intCast_one, Rat.one_mul]
    grind

/-- Compute the normalized Jones polynomial with the boundary matching transfer. -/
def matchingPolynomial (model : Model n (Fin size)) (w : BraidWord n) : Polynomial :=
  addShift [] (trace model w)[model.identity.val]! (-3 * Khovanov.writhe w)
    (Khovanov.paritySign (Khovanov.writhe w))

/-- A checked matching model computes the reference state sum at every
nonzero rational parameter. -/
theorem evaluate_reference_eq_weightedSum (model : Model n M) (a : Rat) (ha : a ≠ 0) (w : BraidWord n) :
    evaluate a (referencePolynomial ⟨n,w⟩) =
      TwoPassTrace.normalize a w * weightedSum model a model.identity w := by
  rw [TwoPassTrace.evaluate_reference a ha,bracketStates_eq]
  simp only [weightedSum,List.map_map,Function.comp_def,model.componentCount_eq]
  rfl

/-- Every coefficient of the matching polynomial equals the challenge coefficient. -/
theorem matchingPolynomial_correct (model : Model n (Fin size))
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (positive : ∀ m, 0 < model.closes m) (w : BraidWord n) (e : Int) :
    coefficient (matchingPolynomial model w) e = jonesCoefficient ⟨n,w⟩ e := by
  rw [← referencePolynomial_correct]
  refine congrFun (coefficient_eq_of_evaluations _ _ ?_) e
  intro a ha
  rw [matchingPolynomial, evaluate_addShift _ ha, evaluate_trace model a ha vertical positive,
    evaluate_reference_eq_weightedSum model a ha]
  simp only [show evaluate a [] = 0 from rfl,Rat.zero_add,TwoPassTrace.normalize]

/-- States reachable after either smoothing of the next crossing. -/
def nextStates (model : Model n (Fin size)) (c : Crossing n)
    (states : List (Fin size)) : List (Fin size) :=
  (states ++ states.map (fun m => (model.appendSmoothing m (c.index,true)).2)).eraseDups

/-- Extend a table of exact suffix polynomials by one crossing. -/
def sparseTraceStep (model : Model n (Fin size)) (c : Crossing n)
    (states : List (Fin size)) (tail : List (Fin size × Polynomial)) :
    List (Fin size × Polynomial) :=
  states.map fun m =>
    let (loops,target) := model.appendSmoothing m (c.index,true)
    (m, addShift (addShift [] ((tail.lookup m).getD []) c.sign.exponent 1)
      (timesLoopPower ((tail.lookup target).getD []) loops) (-c.sign.exponent) 1)

/-- The sparse transfer starting from a specified list of matching states. -/
def sparseTrace (model : Model n (Fin size)) :
    BraidWord n → List (Fin size) → List (Fin size × Polynomial)
  | [], states => states.map fun m => (m, loopPolynomial (model.closes m - 1))
  | c :: w, states =>
    sparseTraceStep model c states (sparseTrace model w (nextStates model c states))

private theorem lookup_map_state (f : Fin size → Polynomial) (states : List (Fin size))
    (m : Fin size) (member : m ∈ states) :
    ((states.map fun j => (j, f j)).lookup m).getD [] = f m := by
  induction states with
  | nil => simp at member
  | cons j states ih =>
    by_cases same : m = j
    · subst j
      simp
    · have off : (m == j) = false := Bool.eq_false_iff.mpr (fun equal => same (beq_iff_eq.mp equal))
      simpa only [List.map_cons, List.lookup, off] using
        ih ((List.mem_cons.mp member).resolve_left same)

private theorem sparseTrace_eq (model : Model n (Fin size)) (w : BraidWord n)
    (states : List (Fin size)) (m : Fin size) (member : m ∈ states) :
    ((sparseTrace model w states).lookup m).getD [] = (trace model w)[m.val]! := by
  induction w generalizing states m with
  | nil => simp only [sparseTrace, lookup_map_state _ _ _ member, trace, List.foldr_nil, lookup_ofFn]
  | cons c w ih =>
    have vertical : m ∈ nextStates model c states :=
      List.mem_eraseDups.mpr (List.mem_append_left _ member)
    have cup : (model.appendSmoothing m (c.index,true)).2 ∈ nextStates model c states :=
      List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_map_of_mem member))
    simp only [sparseTrace, sparseTraceStep, lookup_map_state _ _ _ member, trace, List.foldr_cons, transfer,
      lookup_ofFn, ih _ _ vertical, ih _ _ cup]

/-- Compute the exact polynomial using only matching states reachable from the identity. -/
def matchingPolynomialSparse (model : Model n (Fin size)) (w : BraidWord n) : Polynomial :=
  let poly := ((sparseTrace model w [model.identity]).lookup model.identity).getD []
  addShift [] poly (-3 * Khovanov.writhe w) (Khovanov.paritySign (Khovanov.writhe w))

theorem matchingPolynomialSparse_eq (model : Model n (Fin size)) (w : BraidWord n) :
    matchingPolynomialSparse model w = matchingPolynomial model w := by
  rw [matchingPolynomialSparse, matchingPolynomial,
    sparseTrace_eq model w [model.identity] model.identity List.mem_cons_self]

/-- Compare the full matching polynomial with one on its stored exponents and zero. -/
def matchingUnitTest (model : Model n (Fin size)) (w : BraidWord n) : Bool :=
  let poly := matchingPolynomialSparse model w
  (0 :: poly.map Prod.fst).all fun e => decide (coefficient poly e = oneCoefficient e)

theorem matchingUnitTest_eq_true_iff (model : Model n (Fin size))
    (vertical : ∀ m i, model.appendSmoothing m (i,false) = (0,m))
    (positive : ∀ m, 0 < model.closes m) (w : BraidWord n) :
    matchingUnitTest model w = true ↔ jonesCoefficient ⟨n,w⟩ = oneCoefficient := by
  unfold matchingUnitTest
  rw [matchingPolynomialSparse_eq, List.all_eq_true]
  constructor
  · intro checked
    funext e
    by_cases listed : e ∈ 0 :: (matchingPolynomial model w).map Prod.fst
    · exact (matchingPolynomial_correct model vertical positive w e).symm.trans
        (of_decide_eq_true (checked e listed))
    · simp only [List.mem_cons, not_or] at listed
      rw [← matchingPolynomial_correct model vertical positive w e,
        coefficient_eq_zero_of_absent _ e listed.2]
      simp [oneCoefficient, listed.1]
  · intro unit e _
    apply decide_eq_true
    rw [matchingPolynomial_correct model vertical positive w e, unit]

end Jones.BoundaryMatchingTransfer
