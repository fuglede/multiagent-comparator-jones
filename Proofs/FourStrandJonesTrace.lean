import Proofs.FourStrandTrace
import Proofs.ExactJonesEvaluator
import Proofs.SparseLaurentEvaluation

/-!
# Four-strand Jones evaluations from the two trace blocks

Multiplying the normalized bracket by one loop factor makes every
smoothing contribute exactly one factor per circle. Removing the
vertical monomial from each crossing gives weights `1` and `A^(-2s)`.
The resulting sum obeys the weighted trace recurrence.
-/

namespace Jones.TL₄

open BoundaryMatchingTransfer SparseLaurent

/-- The factor for one bracket circle at the parameter `A = a`. -/
def loopValue (a : Rat) : Rat := -(a ^ (2 : Int)) - a ^ (-2 : Int)

/-- The cap-and-cup weight after taking the vertical crossing factor out. -/
def cupWeight (a : Rat) (s : Sign) : Rat := a ^ (-2 * s.exponent)

def writhe (w : BraidWord 3) : Int := (w.map fun c => c.sign.exponent).sum

/-- The sign in the writhe normalization. -/
def parity (w : BraidWord 3) : Int := if writhe w % 2 = 0 then 1 else -1

private theorem evaluate_timesLoop (a : Rat) (ha : a ≠ 0) (p : Polynomial) :
    evaluate a (timesLoop p) = loopValue a * evaluate a p := by
  rw [timesLoop, evaluate_addShift _ ha, evaluate_addShift _ ha]
  simp only [show evaluate a [] = 0 from rfl, Rat.zero_add, Rat.intCast_neg, Rat.intCast_one, loopValue]
  grind

private theorem evaluate_loopPolynomial (a : Rat) (ha : a ≠ 0) (n : Nat) :
    evaluate a (loopPolynomial n) = loopValue a ^ n := by
  induction n with
  | zero => simp [loopPolynomial, timesLoopPower, evaluate, Rat.mul_one, Rat.add_zero]
  | succ n ih =>
    change evaluate a (timesLoop (loopPolynomial n)) = _
    rw [evaluate_timesLoop a ha, ih, Rat.pow_succ, Rat.mul_comm]

private def smoothingStates : BraidWord 3 → List (List Smoothing × Int)
  | [] => [([], 0)]
  | c :: w =>
    (smoothingStates w).flatMap fun (rs, weight) =>
      [((c.index, false) :: rs, weight), ((c.index, true) :: rs, weight - 2 * c.sign.exponent)]

private theorem bracketStates_smoothingStates (w : BraidWord 3) :
    bracketStates w =
      (smoothingStates w).map fun (rs, weight) => (smoothingRows rs, weight + writhe w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [bracketStates, ih, smoothingStates, List.flatMap_map, List.map_flatMap,
      List.map_cons, List.map_nil, writhe, List.sum_cons, smoothingRows, Smoothing.routing,
      Bool.false_eq_true, ite_false, ite_true]
    congr 1
    funext p
    obtain ⟨rs, weight⟩ := p
    simp only [Prod.mk.injEq, List.cons.injEq, true_and]
    constructor <;> (try simp only [and_true]) <;> omega

private theorem count_pos (m : Matching) (ss : List Smoothing) : 0 < model.count m ss := by
  induction ss generalizing m with
  | nil =>
    change 0 < closes m
    cases m with
    | through => decide
    | oneCup p q =>
      simp only [closes]
      split
      · decide
      · split <;> decide
    | twoCups p q =>
      simp only [closes]
      split <;> decide
  | cons s ss ih =>
    exact Nat.lt_of_lt_of_le (ih (appendSmoothing m s).2) (Nat.le_add_left _ _)

private def stateValue (a : Rat) (m : Matching) (state : List Smoothing × Int) : Rat :=
  a ^ state.2 * loopValue a ^ model.count m state.1

private def weightedSum (a : Rat) (m : Matching) (w : BraidWord 3) : Rat :=
  ((smoothingStates w).map (stateValue a m)).sum

private theorem stateValue_vertical (a : Rat) (m : Matching) (i : Fin 3)
    (rs : List Smoothing) (s : Int) :
    stateValue a m ((i, false) :: rs, s) = stateValue a m (rs, s) := by
  simp [stateValue, Model.count, model, appendSmoothing]

private theorem stateValue_cap (a : Rat) (ha : a ≠ 0) (m : Matching) (c : Crossing 3)
    (rs : List Smoothing) (s : Int) :
    stateValue a m ((c.index, true) :: rs, s - 2 * c.sign.exponent) =
      let step := appendCup m c.index
      cupWeight a c.sign * loopValue a ^ step.1 * stateValue a step.2 (rs, s) := by
  let step := appendCup m c.index
  change a ^ (s - 2 * c.sign.exponent) * loopValue a ^ (step.1 + model.count step.2 rs) =
    cupWeight a c.sign * loopValue a ^ step.1 * (a ^ s * loopValue a ^ model.count step.2 rs)
  rw [show s - 2 * c.sign.exponent = s + (-2 * c.sign.exponent) by omega,
    Rat.zpow_add ha, Lean.Grind.Semiring.pow_add, cupWeight]
  grind

private theorem weightedSum_cons (a : Rat) (ha : a ≠ 0) (m : Matching) (c : Crossing 3)
    (w : BraidWord 3) :
    weightedSum a m (c :: w) =
      let step := appendCup m c.index
      weightedSum a m w + cupWeight a c.sign * loopValue a ^ step.1 * weightedSum a step.2 w := by
  simp only [weightedSum, smoothingStates, List.map_flatMap]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero, Rat.add_zero]
  | cons state states ih =>
    obtain ⟨rs, s⟩ := state
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, stateValue_vertical, stateValue_cap a ha] at ih ⊢
    grind

private theorem weightedSum_trace (a : Rat) (ha : a ≠ 0) (m : Matching) (w : BraidWord 3) :
    weightedSum a m w = weightedTrace (loopValue a) (cupWeight a) m w := by
  induction w generalizing m with
  | nil =>
    rw [weightedTrace_nil]
    simp [weightedSum, smoothingStates, stateValue, Model.count, model, Rat.one_mul, Rat.add_zero]
  | cons c w ih =>
    rw [weightedSum_cons a ha, weightedTrace_cons]
    simp only [ih]

private def addResolved (p : Polynomial) (s : List (Fin 3 × Routing) × Int) : Polynomial :=
  addShift p (loopPolynomial (componentCount s.1 - 1)) s.2 1

private theorem evaluate_foldResolved (a : Rat) (ha : a ≠ 0)
    (ss : List (List (Fin 3 × Routing) × Int)) (p : Polynomial) :
    evaluate a (ss.foldl addResolved p) =
      evaluate a p +
        (ss.map fun (rows, s) => a ^ s * loopValue a ^ (componentCount rows - 1)).sum := by
  induction ss generalizing p with
  | nil => simp [Rat.add_zero]
  | cons state ss ih =>
    obtain ⟨rows, s⟩ := state
    simp only [List.foldl_cons, ih, addResolved, evaluate_addShift _ ha,
      evaluate_loopPolynomial _ ha, List.map_cons, List.sum_cons, Rat.intCast_one, Rat.one_mul]
    exact Rat.add_assoc ..

private theorem evaluate_referencePolynomial (a : Rat) (ha : a ≠ 0) (w : BraidWord 3) :
    evaluate a (ExactEvaluator.referencePolynomial ⟨3, w⟩) =
      (parity w : Rat) * a ^ (-3 * writhe w) *
        ((bracketStates w).map fun (rows, s) => a ^ s * loopValue a ^ (componentCount rows - 1)).sum := by
  change evaluate a (addShift [] ((bracketStates w).foldl addResolved []) (-3 * writhe w) (parity w)) = _
  rw [evaluate_addShift _ ha, evaluate_foldResolved _ ha]
  simp only [show evaluate a [] = 0 from rfl, Rat.zero_add]

private theorem scale_bracketStates (a : Rat) (ha : a ≠ 0) (w : BraidWord 3) :
    loopValue a *
      ((bracketStates w).map fun (rows, s) => a ^ s * loopValue a ^ (componentCount rows - 1)).sum =
        a ^ writhe w * weightedSum a .through w := by
  simp only [bracketStates_smoothingStates, List.map_map, weightedSum, Function.comp_def, smoothing_componentCount]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero]
  | cons state states ih =>
    obtain ⟨rs, s⟩ := state
    have hc := count_pos .through rs
    have succ : model.count .through rs - 1 + 1 = model.count .through rs := by omega
    simp only [List.map_cons, List.sum_cons]
    rw [Rat.mul_add, Rat.mul_add, ih, Rat.zpow_add ha]
    have power : loopValue a ^ model.count .through rs =
        loopValue a ^ (model.count .through rs - 1) * loopValue a := by rw [← Rat.pow_succ, succ]
    unfold stateValue
    rw [power]
    grind

/-- At every nonzero rational bracket parameter, the loop-weighted normalized
Jones evaluation is the writhe factor times the four-strand weighted trace. -/
theorem evaluate_jones_trace (a : Rat) (ha : a ≠ 0) (w : BraidWord 3) :
    loopValue a * evaluate a (ExactEvaluator.referencePolynomial ⟨3, w⟩) =
      (parity w : Rat) * a ^ (-2 * writhe w) *
        ((loopValue a ^ 4 - 3 * loopValue a ^ 2 + 1) +
          (loopValue a ^ 2 - 1) * burauTrace (loopValue a) (cupWeight a) w +
          pairedTrace (loopValue a) (cupWeight a) w) := by
  rw [evaluate_referencePolynomial _ ha]
  rw [show -2 * writhe w = -3 * writhe w + writhe w by omega, Rat.zpow_add ha]
  rw [← weightedTrace_through, ← weightedSum_trace _ ha]
  have scale := scale_bracketStates a ha w
  grind

private theorem cupWeight_eq_generatorWeight (a : Rat) :
    cupWeight a = generatorWeight (a ^ (2 : Int)) (a ^ (-2 : Int)) := by
  funext s
  cases s <;> rfl

private theorem powers_inverse (a : Rat) (ha : a ≠ 0) : a ^ (2 : Int) * a ^ (-2 : Int) = 1 := by
  rw [← Rat.zpow_add ha, show (2 : Int) + -2 = 0 by decide, Rat.zpow_zero]

private theorem powers_squared (a : Rat) (ha : a ≠ 0) (k : Int) :
    (a ^ k) ^ (2 : Nat) = a ^ (k + k) := by
  rw [Rat.pow_succ, Rat.pow_one, Rat.zpow_add ha]

/-- At `t = a^(-4)`, the two blocks give the standard four-strand
Burau trace and the Burau trace of the folded three-strand word. -/
theorem evaluate_jones_burau (a : Rat) (ha : a ≠ 0) (w : BraidWord 3) :
    loopValue a * evaluate a (ExactEvaluator.referencePolynomial ⟨3, w⟩) =
      (parity w : Rat) * a ^ (-2 * writhe w) *
        ((loopValue a ^ 4 - 3 * loopValue a ^ 2 + 1) +
          (loopValue a ^ 2 - 1) * standardBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w +
          foldedBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w) := by
  have t3 := burauTrace_eq_standard _ _ (powers_inverse a ha) w
  have t2 := pairedTrace_eq_folded _ _ (powers_inverse a ha) w
  rw [← cupWeight_eq_generatorWeight, ← loopValue, powers_squared _ ha, powers_squared _ ha] at t3 t2
  rw [evaluate_jones_trace a ha, t3, t2]
  rfl

/-- A unit Jones polynomial forces the exact trace equation at every nonzero
rational bracket parameter. -/
theorem unitJones_trace_constraint (a : Rat) (ha : a ≠ 0) (w : BraidWord 3)
    (unit : jonesCoefficient ⟨3, w⟩ = oneCoefficient) :
    loopValue a =
      (parity w : Rat) * a ^ (-2 * writhe w) *
        ((loopValue a ^ 4 - 3 * loopValue a ^ 2 + 1) +
          (loopValue a ^ 2 - 1) * standardBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w +
          foldedBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w) := by
  have eval := evaluate_jones_burau a ha w
  have eq : evaluate a (ExactEvaluator.referencePolynomial ⟨3, w⟩) = evaluate a [(0, 1)] := by
    apply evaluate_congr
    intro e
    rw [ExactEvaluator.referencePolynomial_correct, unit]
    simp [coefficient, oneCoefficient]
  rw [eq] at eval
  simpa [evaluate, Rat.one_mul, Rat.add_zero, Rat.mul_one] using eval

/-- The factor on the four-strand Burau trace is positive at every nonzero
rational bracket parameter. -/
theorem traceWeight_pos (a : Rat) (ha : a ≠ 0) : 0 < loopValue a ^ 2 - 1 := by
  let q := a ^ (2 : Int)
  let qi := a ^ (-2 : Int)
  have inverse : q * qi = 1 := powers_inverse a ha
  have square : 0 ≤ (q - qi) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  change 0 < (-q - qi) ^ 2 - 1
  grind

/-- For unit Jones polynomial, writhe and the folded Burau trace determine
the four-strand Burau trace at every nonzero rational bracket parameter. -/
theorem unitJones_burauTrace (a : Rat) (ha : a ≠ 0) (w : BraidWord 3)
    (unit : jonesCoefficient ⟨3, w⟩ = oneCoefficient) :
    standardBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w =
      (loopValue a * (parity w : Rat) * a ^ (2 * writhe w) -
        (loopValue a ^ 4 - 3 * loopValue a ^ 2 + 1) -
        foldedBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w) / (loopValue a ^ 2 - 1) := by
  let sign : Rat := parity w
  let scale := sign * a ^ (-2 * writhe w)
  let inverse := sign * a ^ (2 * writhe w)
  have signSq : sign * sign = 1 := by
    dsimp only [sign, parity]
    split <;> decide +kernel
  have powProd : a ^ (-2 * writhe w) * a ^ (2 * writhe w) = 1 := by
    rw [← Rat.zpow_add ha, show -2 * writhe w + 2 * writhe w = 0 by omega, Rat.zpow_zero]
  have scaleInv : scale * inverse = 1 := by
    dsimp only [scale, inverse]
    calc
      _ = (sign * sign) * (a ^ (-2 * writhe w) * a ^ (2 * writhe w)) := by grind
      _ = 1 := by rw [signSq, powProd, Rat.mul_one]
  let d := loopValue a
  let t3 := standardBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w
  let t2 := foldedBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w
  have eq : d = scale * (d ^ 4 - 3 * d ^ 2 + 1 + (d ^ 2 - 1) * t3 + t2) :=
    unitJones_trace_constraint a ha w unit
  have unscale : d * inverse = d ^ 4 - 3 * d ^ 2 + 1 + (d ^ 2 - 1) * t3 + t2 := by
    rw [eq]
    grind
  have ne : d ^ 2 - 1 ≠ 0 := by
    have := traceWeight_pos a ha
    intro he
    change loopValue a ^ 2 - 1 = 0 at he
    grind
  change t3 = (d * sign * a ^ (2 * writhe w) - (d ^ 4 - 3 * d ^ 2 + 1) - t2) / (d ^ 2 - 1)
  have num : d * sign * a ^ (2 * writhe w) - (d ^ 4 - 3 * d ^ 2 + 1) - t2 = t3 * (d ^ 2 - 1) := by
    rw [Rat.mul_assoc d sign]
    change d * inverse - (d ^ 4 - 3 * d ^ 2 + 1) - t2 = _
    rw [unscale]
    grind
  rw [num, Rat.mul_div_cancel ne]

end Jones.TL₄
