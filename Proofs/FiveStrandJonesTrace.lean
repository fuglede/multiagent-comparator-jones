import Proofs.FiveStrandBlocks
import Proofs.ExactJonesEvaluator
import Proofs.SparseLaurentEvaluation

/-!
# Five-strand Jones evaluations from the Temperley–Lieb blocks

The argument is the four-strand one (`Proofs/FourStrandJonesTrace.lean`)
with the verified 42-state transfer `Strands5.model`. Multiplying the
normalized bracket by one loop factor makes every smoothing contribute
one factor per circle. Removing the vertical monomial `A^s` from each
crossing leaves the weights `1` and `A^(-2s)`. The resulting state sum
obeys the transfer recurrence, as does the block-weighted trace of
`FiveStrandBlocks`, and the two agree on the empty word.
-/

namespace Jones.TL₅

open BoundaryMatchingTransfer SparseLaurent

abbrev Smoothing := BoundaryMatchingTransfer.Smoothing 4

/-- The factor for one bracket circle at the parameter `A = a`. -/
def loopValue (a : Rat) : Rat := -(a ^ (2 : Int)) - a ^ (-2 : Int)

/-- The cap-and-cup weight after taking the vertical crossing factor out. -/
def cupWeight (a : Rat) (s : Sign) : Rat := a ^ (-2 * s.exponent)

def writhe (w : BraidWord 4) : Int := (w.map fun c => c.sign.exponent).sum

/-- The sign in the writhe normalization. -/
def parity (w : BraidWord 4) : Int := if writhe w % 2 = 0 then 1 else -1

private theorem closes_pos_all : (List.finRange (41 + 1)).all (fun m => 0 < model.closes m) = true := by
  decide +kernel

private theorem closes_pos (m : State) : 0 < model.closes m := by
  have h := List.all_eq_true.mp closes_pos_all m (List.mem_finRange m)
  simpa using h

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

private def smoothingStates : BraidWord 4 → List (List Smoothing × Int)
  | [] => [([], 0)]
  | c :: w =>
    (smoothingStates w).flatMap fun (rs, weight) =>
      [((c.index, false) :: rs, weight), ((c.index, true) :: rs, weight - 2 * c.sign.exponent)]

private theorem bracketStates_smoothingStates (w : BraidWord 4) :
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

private theorem count_pos (m : State) (ss : List Smoothing) : 0 < model.count m ss := by
  induction ss generalizing m with
  | nil => exact closes_pos m
  | cons s ss ih =>
    exact Nat.lt_of_lt_of_le (ih (model.appendSmoothing m s).2) (Nat.le_add_left _ _)

private def stateValue (a : Rat) (m : State) (state : List Smoothing × Int) : Rat :=
  a ^ state.2 * loopValue a ^ model.count m state.1

private def weightedSum (a : Rat) (m : State) (w : BraidWord 4) : Rat :=
  ((smoothingStates w).map (stateValue a m)).sum

private theorem stateValue_vertical (a : Rat) (m : State) (i : Fin 4)
    (rs : List Smoothing) (s : Int) :
    stateValue a m ((i, false) :: rs, s) = stateValue a m (rs, s) := by
  simp [stateValue, Model.count, Strands5.vertical]

private theorem stateValue_cap (a : Rat) (ha : a ≠ 0) (m : State) (c : Crossing 4)
    (rs : List Smoothing) (s : Int) :
    stateValue a m ((c.index, true) :: rs, s - 2 * c.sign.exponent) =
      cupWeight a c.sign * loopValue a ^ (capStep m c.index).1 *
        stateValue a (capStep m c.index).2 (rs, s) := by
  let step := capStep m c.index
  change a ^ (s - 2 * c.sign.exponent) * loopValue a ^ (step.1 + model.count step.2 rs) =
    cupWeight a c.sign * loopValue a ^ step.1 * (a ^ s * loopValue a ^ model.count step.2 rs)
  rw [show s - 2 * c.sign.exponent = s + (-2 * c.sign.exponent) by omega,
    Rat.zpow_add ha, Lean.Grind.Semiring.pow_add, cupWeight]
  grind

private theorem weightedSum_cons (a : Rat) (ha : a ≠ 0) (m : State) (c : Crossing 4)
    (w : BraidWord 4) :
    weightedSum a m (c :: w) =
      weightedSum a m w + cupWeight a c.sign * loopValue a ^ (capStep m c.index).1 *
        weightedSum a (capStep m c.index).2 w := by
  simp only [weightedSum, smoothingStates, List.map_flatMap]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero, Rat.add_zero]
  | cons state states ih =>
    obtain ⟨rs, s⟩ := state
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.sum_cons, stateValue_vertical, stateValue_cap a ha] at ih ⊢
    grind

private theorem weightedSum_trace (a : Rat) (ha : a ≠ 0) (m : State) (w : BraidWord 4) :
    weightedSum a m w = weightedTrace (loopValue a) (cupWeight a) m w := by
  induction w generalizing m with
  | nil =>
    rw [weightedTrace_nil]
    simp [weightedSum, smoothingStates, stateValue, Model.count, Rat.one_mul, Rat.add_zero]
  | cons c w ih =>
    rw [weightedSum_cons a ha, weightedTrace_cons]
    simp only [ih]

private def addResolved (p : Polynomial) (s : List (Fin 4 × Routing) × Int) : Polynomial :=
  addShift p (loopPolynomial (componentCount s.1 - 1)) s.2 1

private theorem evaluate_foldResolved (a : Rat) (ha : a ≠ 0)
    (ss : List (List (Fin 4 × Routing) × Int)) (p : Polynomial) :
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

private theorem evaluate_referencePolynomial (a : Rat) (ha : a ≠ 0) (w : BraidWord 4) :
    evaluate a (ExactEvaluator.referencePolynomial ⟨4, w⟩) =
      (parity w : Rat) * a ^ (-3 * writhe w) *
        ((bracketStates w).map fun (rows, s) => a ^ s * loopValue a ^ (componentCount rows - 1)).sum := by
  change evaluate a (addShift [] ((bracketStates w).foldl addResolved []) (-3 * writhe w) (parity w)) = _
  rw [evaluate_addShift _ ha, evaluate_foldResolved _ ha]
  simp only [show evaluate a [] = 0 from rfl, Rat.zero_add]

private theorem scale_bracketStates (a : Rat) (ha : a ≠ 0) (w : BraidWord 4) :
    loopValue a *
      ((bracketStates w).map fun (rows, s) => a ^ s * loopValue a ^ (componentCount rows - 1)).sum =
        a ^ writhe w * weightedSum a model.identity w := by
  simp only [bracketStates_smoothingStates, List.map_map, weightedSum, Function.comp_def, model.componentCount_eq]
  induction smoothingStates w with
  | nil => simp [Rat.mul_zero]
  | cons state states ih =>
    obtain ⟨rs, s⟩ := state
    have hc := count_pos model.identity rs
    have succ : model.count model.identity rs - 1 + 1 = model.count model.identity rs := by omega
    simp only [List.map_cons, List.sum_cons]
    rw [Rat.mul_add, Rat.mul_add, ih, Rat.zpow_add ha]
    have power : loopValue a ^ model.count model.identity rs =
        loopValue a ^ (model.count model.identity rs - 1) * loopValue a := by rw [← Rat.pow_succ, succ]
    unfold stateValue
    rw [power]
    grind

/-- At every nonzero rational bracket parameter, the loop-weighted normalized
Jones evaluation of a five-strand word is the writhe factor times the
block-weighted trace `U₅ tr₅ + U₃ tr₃ + U₁ tr₁` of the word. -/
theorem evaluate_jones_trace (a : Rat) (ha : a ≠ 0) (w : BraidWord 4) :
    loopValue a * evaluate a (ExactEvaluator.referencePolynomial ⟨4, w⟩) =
      (parity w : Rat) * a ^ (-2 * writhe w) *
        weightedTrace (loopValue a) (cupWeight a) model.identity w := by
  rw [evaluate_referencePolynomial _ ha]
  rw [show -2 * writhe w = -3 * writhe w + writhe w by omega, Rat.zpow_add ha]
  rw [← weightedSum_trace _ ha]
  have scale := scale_bracketStates a ha w
  grind

end Jones.TL₅
