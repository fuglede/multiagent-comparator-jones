import Proofs.TemperleyLiebZeroTrace
import Proofs.TemperleyLiebZeroTensor
import Proofs.FoxPrincipalMinors
import Proofs.SparseLaurentRingEvaluation
import Proofs.ExactJonesEvaluator
import Proofs.JonesMarkovInvariance
import Proofs.JonesCrossingSkein
import Proofs.KhovanovSmallRank
import Proofs.KhovanovAdequacy
import Init.GrindInstances.Ring.Fin

/-! Any compatible closure trace evaluates the normalized Jones state sum
in a ring where the bracket loop value vanishes. -/

namespace Jones.TemperleyLiebZero

open Lean.Grind SparseLaurent FiniteRingSum
open BoundaryMatchingTransfer (Smoothing smoothingRows)
open StabilizationSmoothing (Rows)

attribute [local instance] Lean.Grind.Ring.intCast

private def smoothingOfRow (r : Fin n × Routing) : Smoothing n :=
  (r.1, match r.2 with | .capCup => true | _ => false)

private theorem smoothingRows_of_rows (rows : Rows n) (valid : ∀ r ∈ rows, r.2 ≠ .crossed) :
    smoothingRows (rows.map smoothingOfRow) = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨i, route⟩ := r
    have tail := ih (fun row mem => valid row (List.mem_cons_of_mem _ mem))
    have head := valid (i,route) List.mem_cons_self
    cases route
    · exact (head rfl).elim
    · exact congrArg ((i,Routing.vertical) :: ·) tail
    · exact congrArg ((i,Routing.capCup) :: ·) tail

private theorem bracketStates_smoothing {w : BraidWord n} {state : Rows n × Int}
    (mem : state ∈ bracketStates w) : ∀ r ∈ state.1, r.2 ≠ .crossed := by
  induction w generalizing state with
  | nil =>
    simp only [bracketStates, List.mem_singleton] at mem
    subst state
    simp
  | cons c w ih =>
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨rows,e⟩ := p
    have valid := ih hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals
      intro r hr
      rcases List.mem_cons.mp hr with rfl | rest
      · intro clash; cases clash
      · exact valid r rest

private def addState (p : Polynomial) (state : Rows n × Int) : Polynomial :=
  addShift p (loopPolynomial (componentCount state.1 - 1)) state.2 1

private theorem coefficient_reference_skein (front back : BraidWord n) (i : Fin n) (e : Int) :
    coefficient (addShift (addShift []
      (ExactEvaluator.referencePolynomial ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) 4 1)
      (ExactEvaluator.referencePolynomial ⟨n,front ++ ⟨i,.negative⟩ :: back⟩) (-4) (-1)) e =
    coefficient (addShift (addShift []
      (ExactEvaluator.referencePolynomial ⟨n,front ++ back⟩) (-2) 1)
      (ExactEvaluator.referencePolynomial ⟨n,front ++ back⟩) 2 (-1)) e := by
  simp only [coefficient_addShift]
  have empty : coefficient [] e = 0 := rfl
  rw [empty, show e - (-4) = e + 4 by omega, show e - (-2) = e + 2 by omega]
  simpa only [ExactEvaluator.referencePolynomial_correct, Int.one_mul, Int.neg_mul, Int.zero_add,
    Int.sub_eq_add_neg] using jonesCoefficient_skein front back i e

section

variable {K : Type} [CommRing K]
variable (weight : Int → K) (weightZero : weight 0 = 1)
variable (weightAdd : ∀ a b, weight (a+b) = weight a*weight b)
variable (loopZero : weight 2+weight (-2) = 0)

include weightZero weightAdd loopZero in
private theorem weightedEval_loopPolynomial_zero (m : Nat) :
    weightedEval weight (loopPolynomial m) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [loopPolynomial, timesLoopPower, weightZero, Ring.intCast_one, Semiring.one_mul,
      Semiring.add_zero]
  | succ m =>
    change weightedEval weight (timesLoop (loopPolynomial m)) = 0
    simp only [timesLoop, weightedEval_addShift weight weightAdd, weightedEval_nil, Ring.intCast_neg,
      Ring.intCast_one]
    grind only

include weightZero weightAdd loopZero in
private theorem weightedEval_states (states : List (Rows n × Int)) (acc : Polynomial) :
    weightedEval weight (states.foldl addState acc) =
      weightedEval weight acc + sumOver states (fun (rows,e) =>
        weight e * (if componentCount rows = 1 then 1 else 0)) := by
  induction states generalizing acc with
  | nil => simp [sumOver, Semiring.add_zero]
  | cons state states ih =>
    obtain ⟨rows,e⟩ := state
    rw [List.foldl_cons, ih, addState, weightedEval_addShift weight weightAdd,
      weightedEval_loopPolynomial_zero weight weightZero weightAdd loopZero]
    have same : componentCount rows - 1 = 0 ↔ componentCount rows = 1 := by
      have positive := ResolutionThreeRoutings.componentCount_positive rows
      omega
    simp only [same, sumOver, List.foldr_cons,
      Ring.intCast_one, Semiring.one_mul]
    grind only

/-- The state exponent and the trace of its cap word. -/
def operatorWeight (a : ClosureTrace K) (state : Rows n × Int) : K :=
  weight state.2 * a.trace n (some (selectedCaps (state.1.map smoothingOfRow)))

private theorem operatorWeight_eq (a : ClosureTrace K) (state : Rows n × Int)
    (valid : ∀ r ∈ state.1, r.2 ≠ .crossed) :
    operatorWeight weight a state = weight state.2 * (if componentCount state.1 = 1 then 1 else 0) := by
  unfold operatorWeight
  rw [a.eq_oneCircle_smoothing, smoothingRows_of_rows _ valid]

private theorem sum_operatorWeight_eq (a : ClosureTrace K) (w : BraidWord n) :
    sumOver (bracketStates w) (operatorWeight weight a) =
      sumOver (bracketStates w) (fun (rows,e) => weight e*(if componentCount rows = 1 then 1 else 0)) := by
  have congrSum (ss : List (Rows n × Int)) (valid : ∀ s ∈ ss, ∀ r ∈ s.1, r.2 ≠ .crossed) :
      sumOver ss (fun (rows,e) => weight e*(if componentCount rows = 1 then 1 else 0)) =
        sumOver ss (operatorWeight weight a) := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      unfold sumOver
      simp only [List.foldr_cons, operatorWeight_eq weight a s (valid s List.mem_cons_self)]
      exact congrArg (weight s.2*(if componentCount s.1 = 1 then 1 else 0) + ·)
        (ih (fun u hu => valid u (List.mem_cons_of_mem _ hu)))
  exact (congrSum _ (fun s hs => bracketStates_smoothing hs)).symm

include weightZero weightAdd loopZero in
/-- Evaluate every resolved Jones state by its cap word in any compatible
trace when the bracket loop value is zero. -/
theorem weightedEval_reference_of_zero_loop (a : ClosureTrace K) (w : BraidWord n) :
    weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,w⟩) =
      Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * weight (-3*Khovanov.writhe w) *
        sumOver (bracketStates w) (operatorWeight weight a) := by
  change weightedEval weight (addShift [] ((bracketStates w).foldl addState [])
    (-3*Khovanov.writhe w) (Khovanov.paritySign (Khovanov.writhe w))) = _
  rw [weightedEval_addShift weight weightAdd, weightedEval_states weight weightZero weightAdd loopZero]
  simp only [weightedEval_nil, Semiring.add_comm (0 : K), Semiring.add_zero]
  congr 1
  exact (sum_operatorWeight_eq weight a w).symm

include weightZero weightAdd loopZero in
/-- At zero bracket loop value, the difference between the two normalized
crossings is twice the weight of `A^2` times the oriented smoothing. -/
theorem weightedEval_zero_loop_skein (front back : BraidWord n) (i : Fin n) :
    weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,front ++ ⟨i,.positive⟩ :: back⟩) -
        weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,front ++ ⟨i,.negative⟩ :: back⟩) =
      (weight 2 + weight 2) *
        weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,front ++ back⟩) := by
  have skein := weightedEval_congr weight (coefficient_reference_skein front back i)
  simp only [weightedEval_addShift weight weightAdd, weightedEval_nil, Ring.intCast_one,
    Ring.intCast_neg, Semiring.one_mul, Semiring.add_comm (0 : K), Semiring.add_zero] at skein
  have inverse : weight 2 * weight (-2) = 1 := by
    rw [← weightAdd]
    exact weightZero
  have fourth : weight 4 = weight 2 * weight 2 := weightAdd 2 2
  have inverseFourth : weight (-4) = weight (-2) * weight (-2) := by
    rw [show (-4 : Int) = -2 + -2 by decide +kernel, weightAdd]
  grind only

include weightZero weightAdd loopZero in
/-- A unit-Jones braid gives the constant one under every compatible
zero-loop trace evaluation, at any width. -/
theorem unitJones_trace_of_zero_loop (a : ClosureTrace K) (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * weight (-3*Khovanov.writhe w) *
        sumOver (bracketStates w) (operatorWeight weight a) = 1 := by
  rw [← weightedEval_reference_of_zero_loop weight weightZero weightAdd loopZero a w]
  have equal : weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,w⟩ : Polynomial) =
    weightedEval weight ([(0,1)] : Polynomial) := by
    apply weightedEval_congr
    intro degree
    rw [ExactEvaluator.referencePolynomial_correct, unit]
    simp [oneCoefficient, coefficient]
  rw [equal]
  simp [weightZero, Ring.intCast_one, Semiring.one_mul, Semiring.add_zero]

end

/-- Reduction of the powers of the bracket parameter two modulo seventeen. -/
def modSeventeenWeight (e : Int) : Fin 17 := (2 : Fin 17)^(e%8).toNat

private theorem residue_eight (e : Int) :
    e%8 = 0 ∨ e%8 = 1 ∨ e%8 = 2 ∨ e%8 = 3 ∨ e%8 = 4 ∨ e%8 = 5 ∨ e%8 = 6 ∨ e%8 = 7 := by
  omega

private theorem modSeventeenWeight_add (a b : Int) :
    modSeventeenWeight (a+b) = modSeventeenWeight a*modSeventeenWeight b := by
  unfold modSeventeenWeight
  rw [Int.add_emod]
  rcases residue_eight a with h | h | h | h | h | h | h | h <;>
    rcases residue_eight b with k | k | k | k | k | k | k | k <;> rw [h,k] <;> decide +kernel

/-- At bracket parameter two modulo seventeen, any compatible trace
computes a necessary condition for unit Jones at every braid width. -/
theorem unitJones_trace_mod_seventeen (a : ClosureTrace (Fin 17)) (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * modSeventeenWeight (-3*Khovanov.writhe w) *
        sumOver (bracketStates w) (operatorWeight modSeventeenWeight a) = 1 :=
  unitJones_trace_of_zero_loop modSeventeenWeight (by decide +kernel) modSeventeenWeight_add
    (by decide +kernel) a w unit

private def reducedPrefix : (n : Nat) → Word n → Option (Word n)
  | 0, w => some w
  | n+1, w => (reduceRight n w).word

private theorem reducedPrefix_rel (n : Nat) (w : Word n) :
    Rel n (some w) (reducedPrefix n w) := by
  cases n with
  | zero => exact .refl _
  | succ n => exact reduceRight_correct n w

section

variable {K : Type} [CommRing K] (weight : Int → K)

private def shiftedStateWeight (front : Option (Word n)) (shift : Int)
    (state : Rows n × Int) : K :=
  weight (state.2+shift) *
    (reductionTrace K).trace n
      (front.map (· ++ selectedCaps (state.1.map smoothingOfRow)))

private theorem shiftedStateWeight_rel {u v : Option (Word n)} (related : Rel n u v)
    (shift : Int) (state : Rows n × Int) :
    shiftedStateWeight weight u shift state = shiftedStateWeight weight v shift state := by
  unfold shiftedStateWeight
  congr 1
  simpa only [inContext, List.nil_append] using
    (reductionTrace K).respects n (related.context [] (selectedCaps (state.1.map smoothingOfRow)))

private theorem shiftedStateWeight_none (shift : Int) (state : Rows n × Int) :
    shiftedStateWeight weight none shift state = 0 := by
  simp only [shiftedStateWeight, Option.map_none, (reductionTrace K).zero n, Semiring.mul_zero]

private theorem shiftedStateSum_cons (c : Crossing n) (w : BraidWord n) (front : Word n) (shift : Int) :
    sumOver (bracketStates (c::w)) (shiftedStateWeight weight (some front) shift) =
      sumOver (bracketStates w) (shiftedStateWeight weight (some front) (shift+c.sign.exponent)) +
      sumOver (bracketStates w) (shiftedStateWeight weight (some (front++[c.index])) (shift-c.sign.exponent)) := by
  simp only [bracketStates]
  generalize bracketStates w = states
  induction states with
  | nil => simp [sumOver, Semiring.add_zero]
  | cons state states ih =>
    obtain ⟨rows,e⟩ := state
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, sumOver, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [shiftedStateWeight, List.map_cons, selectedCaps, List.filterMap_cons,
      smoothingOfRow, Option.map_some, Bool.false_eq_true, ite_false, ite_true, List.append_assoc,
      List.singleton_append, show e+c.sign.exponent+shift = e+(shift+c.sign.exponent) by omega,
      show e-c.sign.exponent+shift = e+(shift-c.sign.exponent) by omega]
    grind only

private def accumulateWeight (w : BraidWord n) (front : Word n) (shift : Int) : K :=
  match w with
  | [] => weight shift * (reductionTrace K).trace n (some front)
  | c::tail =>
    accumulateWeight tail front (shift+c.sign.exponent) +
      match reducedPrefix n (front++[c.index]) with
      | none => 0
      | some caps => accumulateWeight tail caps (shift-c.sign.exponent)

private theorem accumulateWeight_eq_states (w : BraidWord n) (front : Word n) (shift : Int) :
    accumulateWeight weight w front shift =
      sumOver (bracketStates w) (shiftedStateWeight weight (some front) shift) := by
  induction w generalizing front shift with
  | nil => simp [accumulateWeight, bracketStates, sumOver, shiftedStateWeight, selectedCaps, Semiring.add_zero]
  | cons c w ih =>
    rw [accumulateWeight, shiftedStateSum_cons, ih]
    congr 1
    let caps := reducedPrefix n (front++[c.index])
    have weights := shiftedStateWeight_rel weight (reducedPrefix_rel n (front++[c.index])) (shift-c.sign.exponent)
    change (match caps with
      | none => 0
      | some caps => accumulateWeight weight w caps (shift-c.sign.exponent)) = _
    have sumEq : sumOver (bracketStates w) (shiftedStateWeight weight (some (front++[c.index])) (shift-c.sign.exponent)) =
        sumOver (bracketStates w) (shiftedStateWeight weight caps (shift-c.sign.exponent)) := by
      congr 1
      funext state
      exact weights state
    rw [sumEq]
    cases caps with
    | none =>
      have vanish : shiftedStateWeight weight (none : Option (Word n)) (shift-c.sign.exponent) =
          fun _ => 0 := funext (shiftedStateWeight_none weight _)
      rw [vanish, sumOver_zero]
    | some caps => exact ih caps _

private theorem accumulateWeight_eq_operatorWeight (w : BraidWord n) (shift : Int) :
    accumulateWeight weight w [] shift =
      sumOver (bracketStates w) (operatorWeight (fun e => weight (e+shift)) (reductionTrace K)) := by
  rw [accumulateWeight_eq_states]
  rfl

end

/-- The normalized Jones value at bracket parameter two modulo seventeen,
computed from cap-word reductions at any width. -/
def evalModSeventeen (w : BraidWord n) : Fin 17 :=
  Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * modSeventeenWeight (-3*Khovanov.writhe w) *
    accumulateWeight modSeventeenWeight w [] 0

/-- A unit Jones polynomial passes the computable modulo-seventeen test. -/
theorem evalModSeventeen_of_unitJones (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : evalModSeventeen w = 1 := by
  unfold evalModSeventeen
  rw [accumulateWeight_eq_operatorWeight]
  simpa only [Int.add_zero] using unitJones_trace_mod_seventeen (reductionTrace (Fin 17)) w unit

/-- The integer weight for the exponents that become integral powers of
`t = A⁻⁴`, evaluated at `t = -1`. -/
def minusOneWeight (e : Int) : Int :=
  if e % 8 = 0 then 1 else if e % 8 = 4 then -1 else 0

private theorem minusOneWeight_add_four (e : Int) :
    minusOneWeight (e+4) = -(minusOneWeight e) := by
  unfold minusOneWeight
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem weightedSum_minusOne_add_four (p : Polynomial) (shift : Int) :
    weightedSum p (fun e => minusOneWeight (e+(shift+4))) =
      -weightedSum p (fun e => minusOneWeight (e+shift)) := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [← Int.add_assoc, minusOneWeight_add_four, ih, Int.mul_neg]
    omega

private theorem weightedSum_loop_zero (p : Polynomial) (shift : Int) :
    weightedSum (timesLoop p) (fun k => minusOneWeight (k+shift)) = 0 := by
  rw [timesLoop, weightedSum_addShift, weightedSum_addShift]
  change 0 + (-1) * weightedSum p (fun k => minusOneWeight (k+2+shift)) +
    (-1) * weightedSum p (fun k => minusOneWeight (k+(-2)+shift)) = 0
  have cancel : weightedSum p (fun k => minusOneWeight (k+2+shift)) =
      -weightedSum p (fun k => minusOneWeight (k+(-2)+shift)) := by
    simp only [Int.add_assoc, show (2 : Int)+shift = (-2)+shift+4 by omega]
    simpa only [Int.add_assoc] using weightedSum_minusOne_add_four p ((-2)+shift)
  rw [cancel]
  omega

private theorem weightedSum_loopPolynomial_minusOne (m : Nat) (shift : Int) :
    weightedSum (loopPolynomial m) (fun k => minusOneWeight (k+shift)) =
      if m = 0 then minusOneWeight shift else 0 := by
  cases m with
  | zero => simp [loopPolynomial, timesLoopPower, weightedSum]
  | succ m => exact weightedSum_loop_zero _ _

private theorem weightedSum_states_minusOne (states : List (Rows n × Int))
    (acc : Polynomial) (shift : Int) :
    weightedSum (states.foldl addState acc) (fun k => minusOneWeight (k+shift)) =
      weightedSum acc (fun k => minusOneWeight (k+shift)) +
        sumOver states (fun (rows,e) =>
          minusOneWeight (e+shift) * (if componentCount rows = 1 then 1 else 0)) := by
  induction states generalizing acc with
  | nil => simp [sumOver]
  | cons state states ih =>
    obtain ⟨rows,e⟩ := state
    rw [List.foldl_cons, ih, addState, weightedSum_addShift]
    have same : componentCount rows - 1 = 0 ↔ componentCount rows = 1 := by
      have positive := ResolutionThreeRoutings.componentCount_positive rows
      omega
    have reassoc : (fun k => minusOneWeight (k+e+shift)) =
        (fun k => minusOneWeight (k+(e+shift))) := by
      funext k
      rw [Int.add_assoc]
    rw [reassoc, weightedSum_loopPolynomial_minusOne]
    simp only [same]
    by_cases one : componentCount rows = 1 <;>
      simp [sumOver, one, Int.add_assoc]

private def evalAtMinusOneShift (w : BraidWord n) (shift : Int) : Int :=
  let wr := Khovanov.writhe w
  Khovanov.paritySign wr * accumulateWeight minusOneWeight w [] (-3*wr+shift)

private theorem evalAtMinusOneShift_eq_reference (w : BraidWord n) (shift : Int) :
    evalAtMinusOneShift w shift =
      weightedSum (ExactEvaluator.referencePolynomial ⟨n,w⟩) (fun e => minusOneWeight (e+shift)) := by
  let normalization := -3*Khovanov.writhe w
  let sign := Khovanov.paritySign (Khovanov.writhe w)
  change sign * accumulateWeight minusOneWeight w [] (normalization+shift) =
    weightedSum (addShift [] ((bracketStates w).foldl addState []) normalization sign)
      (fun e => minusOneWeight (e+shift))
  rw [accumulateWeight_eq_operatorWeight, weightedSum_addShift]
  simp only [Int.add_assoc, weightedSum_states_minusOne]
  change sign * _ = 0 + sign*(0+_)
  rw [Int.zero_add, Int.zero_add]
  congr 1
  rw [sum_operatorWeight_eq]

/-- Evaluate the normalized Jones coefficients at `t = -1` over the
integers. Reduce each new cap word and skip branches that reduce to zero. -/
def evalAtMinusOne (w : BraidWord n) : Int := evalAtMinusOneShift w 0

/-- The imaginary coordinate of the exact specialization at `A^2 = i`. -/
def evalAtMinusOneImaginary (w : BraidWord n) : Int := evalAtMinusOneShift w (-2)

/-- The integer cap-word evaluator computes the real coordinate of the
normalized Laurent polynomial at `A^2 = i`. -/
theorem evalAtMinusOne_eq_reference (w : BraidWord n) :
    evalAtMinusOne w = weightedSum (ExactEvaluator.referencePolynomial ⟨n,w⟩) minusOneWeight := by
  simpa only [evalAtMinusOne, Int.add_zero] using evalAtMinusOneShift_eq_reference w 0

theorem evalAtMinusOneImaginary_eq_reference (w : BraidWord n) :
    evalAtMinusOneImaginary w =
      weightedSum (ExactEvaluator.referencePolynomial ⟨n,w⟩) (fun e => minusOneWeight (e-2)) :=
  evalAtMinusOneShift_eq_reference w (-2)

private theorem evalAtMinusOneShift_skein (front back : BraidWord n) (i : Fin n) (shift : Int) :
    evalAtMinusOneShift (front ++ ⟨i,.positive⟩ :: back) shift -
        evalAtMinusOneShift (front ++ ⟨i,.negative⟩ :: back) shift =
      2 * evalAtMinusOneShift (front ++ back) (shift+2) := by
  let positive := ExactEvaluator.referencePolynomial ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
  let negative := ExactEvaluator.referencePolynomial ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
  let smoothing := ExactEvaluator.referencePolynomial ⟨n,front ++ back⟩
  let value (p : Polynomial) (offset : Int) := weightedSum p (fun e => minusOneWeight (e+offset))
  have skein := weightedSum_congr (funext (coefficient_reference_skein front back i))
    (fun e => minusOneWeight (e+shift))
  simp only [weightedSum_addShift] at skein
  simp only [Int.add_assoc] at skein
  change 0 + (1 * value positive (4+shift) + (-1) * value negative (-4+shift)) =
    0 + (1 * value smoothing (-2+shift) + (-1) * value smoothing (2+shift)) at skein
  have turn (p : Polynomial) (offset : Int) : value p (offset+4) = -value p offset :=
    weightedSum_minusOne_add_four p offset
  rw [show 4+shift = shift+4 by omega, turn,
    show 2+shift = (-2+shift)+4 by omega, turn] at skein
  have turnNegative := turn negative (-4+shift)
  rw [show -4+shift+4 = shift by omega] at turnNegative
  simp only [evalAtMinusOneShift_eq_reference]
  change value positive shift - value negative shift = 2 * value smoothing (shift+2)
  rw [show shift+2 = (-2+shift)+4 by omega, turn]
  omega

/-- The exact zero-loop skein relation in its real and imaginary coordinates.
The oriented smoothing of a knot crossing can contribute in the imaginary
coordinate even when its ordinary integer specialization vanishes. -/
theorem evalAtMinusOne_skein (front back : BraidWord n) (i : Fin n) :
    evalAtMinusOne (front ++ ⟨i,.positive⟩ :: back) -
        evalAtMinusOne (front ++ ⟨i,.negative⟩ :: back) =
      -2 * evalAtMinusOneImaginary (front ++ back) ∧
    evalAtMinusOneImaginary (front ++ ⟨i,.positive⟩ :: back) -
        evalAtMinusOneImaginary (front ++ ⟨i,.negative⟩ :: back) =
      2 * evalAtMinusOne (front ++ back) := by
  constructor
  · have skein := evalAtMinusOneShift_skein front back i 0
    have turn : evalAtMinusOneShift (front ++ back) 2 =
        -evalAtMinusOneShift (front ++ back) (-2) := by
      simp only [evalAtMinusOneShift_eq_reference]
      simpa only [show (-2 : Int)+4 = 2 by decide +kernel] using
        weightedSum_minusOne_add_four (ExactEvaluator.referencePolynomial ⟨n,front ++ back⟩) (-2)
    change evalAtMinusOneShift _ 0 - evalAtMinusOneShift _ 0 =
      -2 * evalAtMinusOneShift _ (-2)
    rw [show (0 : Int)+2 = 2 by decide +kernel, turn] at skein
    omega
  · simpa only [evalAtMinusOneImaginary, evalAtMinusOne, show (-2 : Int)+2 = 0 by decide +kernel]
      using evalAtMinusOneShift_skein front back i (-2)

/-- The integer cap-word evaluation is invariant under Markov moves. -/
theorem evalAtMinusOne_markov {b c : Braid} (equivalent : MarkovEquivalent b c) :
    evalAtMinusOne b.word = evalAtMinusOne c.word := by
  cases b
  cases c
  rw [evalAtMinusOne_eq_reference, evalAtMinusOne_eq_reference]
  apply weightedSum_congr
  funext degree
  simp only [ExactEvaluator.referencePolynomial_correct, jonesCoefficient_markov equivalent]

/-- The imaginary coordinate is invariant under every Markov move. -/
theorem evalAtMinusOneImaginary_markov {b c : Braid} (equivalent : MarkovEquivalent b c) :
    evalAtMinusOneImaginary b.word = evalAtMinusOneImaginary c.word := by
  cases b
  cases c
  rw [evalAtMinusOneImaginary_eq_reference, evalAtMinusOneImaginary_eq_reference]
  apply weightedSum_congr
  funext degree
  simp only [ExactEvaluator.referencePolynomial_correct, jonesCoefficient_markov equivalent]

/-- Unit Jones forces the exact integer test to return one. -/
theorem evalAtMinusOne_of_unitJones (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : evalAtMinusOne w = 1 := by
  rw [evalAtMinusOne_eq_reference]
  have equal : coefficient (ExactEvaluator.referencePolynomial ⟨n,w⟩) = coefficient [(0,1)] := by
    funext degree
    rw [ExactEvaluator.referencePolynomial_correct, unit]
    simp [oneCoefficient, coefficient]
  rw [weightedSum_congr equal]
  decide +kernel

private theorem weightedSum_on_support (p : Polynomial) (w : Int → Int) (keys : List Int)
    (distinct : keys.Nodup) (cover : ∀ e, e ∉ keys → coefficient p e * w e = 0) :
    weightedSum p w = (keys.map fun e => coefficient p e * w e).sum := by
  let weighted : Polynomial := p.map fun (e,a) => (e,a*w e)
  let indexed : Polynomial := keys.map fun e => (e,coefficient p e*w e)
  have weightedCoeff (e : Int) : coefficient weighted e = coefficient p e*w e := by
    dsimp [weighted]
    clear cover indexed weighted
    induction p with
    | nil => simp [coefficient]
    | cons term p ih =>
      obtain ⟨d,a⟩ := term
      change (if e = d then a*w d else 0) + coefficient (p.map fun (j,b) => (j,b*w j)) e =
        ((if e = d then a else 0) + coefficient p e)*w e
      rw [ih, Int.add_mul]
      by_cases same : e = d <;> simp [same]
  have indexedCoeff (e : Int) : coefficient indexed e = coefficient p e*w e := by
    change ((keys.map (fun d => (d,coefficient p d*w d))).map
      (fun (d,a) => if e = d then a else 0)).sum = _
    simp only [List.map_map, Function.comp_def, eq_comm (a := e)]
    rw [List.sum_eq_foldr, List.foldr_map]
    change sumOver keys (fun d => if d = e then coefficient p d*w d else 0) = _
    rw [sumOver_single _ _ _ distinct]
    by_cases mem : e ∈ keys <;> simp [mem, cover]
  have same : coefficient weighted = coefficient indexed := funext fun e =>
    (weightedCoeff e).trans (indexedCoeff e).symm
  simpa [weightedSum, weighted, indexed, List.map_map, Function.comp_def] using
    weightedSum_congr same (fun _ => 1)

/-- At zero bracket loop value, the specialization of a knot is real. -/
theorem evalAtMinusOneImaginary_eq_zero_of_isKnot {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) :
    evalAtMinusOneImaginary w = 0 := by
  rw [evalAtMinusOneImaginary_eq_reference]
  apply weightedSum_on_support _ _ [] List.nodup_nil
  intro e _
  rw [ExactEvaluator.referencePolynomial_correct]
  by_cases multiple : e%4 = 0
  · have zero : minusOneWeight (e-2) = 0 := by
      unfold minusOneWeight
      split <;> (try split) <;> omega
    rw [zero, Int.mul_zero]
  · rw [Khovanov.Adequacy.jonesCoefficient_eq_zero_of_not_multiple_of_four _ knot e multiple,
      Int.zero_mul]

private def sampledDegrees (scale : Int) (count : Nat) : List Int :=
  (List.range count).map fun (k : Nat) => scale*((k : Int)+1)

private theorem sampledDegrees_nodup (scale : Int) (count : Nat) (sign : scale = -4 ∨ scale = 4) :
    (sampledDegrees scale count).Nodup := by
  unfold sampledDegrees List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp (l := List.range count) (R := (· ≠ ·)) _ List.nodup_range
  intro a b different equal
  rcases sign with rfl | rfl <;> omega

private theorem minusOneWeight_sample (scale degree : Int) (sign : scale = -4 ∨ scale = 4) :
    minusOneWeight (scale*degree) = Khovanov.paritySign degree := by
  rcases sign with rfl | rfl <;>
    unfold minusOneWeight Khovanov.paritySign <;>
    split <;> (try split) <;> (try split) <;> omega

/-- The pruned trace computes the signed Jones specialization used by the
small-rank obstructions. -/
theorem evalAtMinusOne_eq_jonesAtMinusOne (b : Braid) :
    evalAtMinusOne b.word = Khovanov.SmallRank.jonesAtMinusOne b := by
  let lo := (CoefficientSupport.exponentInterval b).1
  let hi := (CoefficientSupport.exponentInterval b).2
  let negative := sampledDegrees (-4) (lo.natAbs/4)
  let positive := sampledDegrees 4 (hi.natAbs/4)
  let keys := 0 :: negative++positive
  have ⟨loZero, hiZero⟩ : lo ≤ 0 ∧ 0 ≤ hi := CoefficientSupport.exponentInterval_has_zero b
  have negative_sign (e : Int) (mem : e ∈ negative) : e < 0 := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    omega
  have positive_sign (e : Int) (mem : e ∈ positive) : 0 < e := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    omega
  have distinct : keys.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append.mpr ⟨sampledDegrees_nodup _ _ (Or.inl rfl),
      sampledDegrees_nodup _ _ (Or.inr rfl), ?_⟩⟩
    · intro mem
      rcases List.mem_append.mp mem with lower | upper
      · have := negative_sign 0 lower
        omega
      · have := positive_sign 0 upper
        omega
    · intro e lower f upper
      have := negative_sign e lower
      have := positive_sign f upper
      omega
  have inKeys (e : Int) (lower : lo ≤ e) (upper : e ≤ hi) (divisible : e%4 = 0) : e ∈ keys := by
    rcases Int.lt_trichotomy e 0 with below | equal | above
    · let k := ((-e)/4-1).toNat
      have castK : (k : Int) = (-e)/4-1 := Int.toNat_of_nonneg (by omega)
      have castLimit : ((lo.natAbs/4 : Nat) : Int) = (-lo)/4 := by
        rw [Int.natCast_ediv, Int.ofNat_natAbs_of_nonpos loZero]
        rfl
      have bound : k < lo.natAbs/4 := by omega
      have mem : e ∈ negative := List.mem_map.mpr ⟨k, List.mem_range.mpr bound, by omega⟩
      exact List.mem_cons_of_mem _ (List.mem_append_left _ mem)
    · rw [equal]
      exact List.mem_cons_self
    · let k := (e/4-1).toNat
      have castK : (k : Int) = e/4-1 := Int.toNat_of_nonneg (by omega)
      have castLimit : ((hi.natAbs/4 : Nat) : Int) = hi/4 := by
        rw [Int.natCast_ediv, Int.ofNat_natAbs_of_nonneg hiZero]
        rfl
      have bound : k < hi.natAbs/4 := by omega
      have mem : e ∈ positive := List.mem_map.mpr ⟨k, List.mem_range.mpr bound, by omega⟩
      exact List.mem_cons_of_mem _ (List.mem_append_right _ mem)
  have cover (e : Int) (outside : e ∉ keys) :
      coefficient (ExactEvaluator.referencePolynomial b) e * minusOneWeight e = 0 := by
    rw [ExactEvaluator.referencePolynomial_correct]
    by_cases divisible : e%4 = 0
    · have outsideSupport : e < lo ∨ hi < e := by
        by_cases inside : lo ≤ e ∧ e ≤ hi
        · exact (outside (inKeys e inside.1 inside.2 divisible)).elim
        · omega
      rw [CoefficientSupport.jonesCoefficient_outside b e outsideSupport, Int.zero_mul]
    · have zero : minusOneWeight e = 0 := by
        unfold minusOneWeight
        split <;> (try split) <;> omega
      rw [zero, Int.mul_zero]
  cases b with
  | mk gaps word =>
    rw [evalAtMinusOne_eq_reference, weightedSum_on_support _ _ _ distinct cover]
    simp only [keys, negative, positive, sampledDegrees, List.map_cons, List.map_append, List.map_map,
      List.sum_cons, List.sum_append, Function.comp_def, ExactEvaluator.referencePolynomial_correct]
    simp only [minusOneWeight_sample (-4) _ (Or.inl rfl), minusOneWeight_sample 4 _ (Or.inr rfl)]
    simp [minusOneWeight, Khovanov.SmallRank.jonesAtMinusOne, Int.mul_comm]
    rfl

/-- The modular cap-word evaluation computes the reference specialization. -/
theorem evalModSeventeen_eq_reference (w : BraidWord n) :
    evalModSeventeen w = weightedEval modSeventeenWeight (ExactEvaluator.referencePolynomial ⟨n,w⟩) := by
  unfold evalModSeventeen
  rw [accumulateWeight_eq_operatorWeight]
  simpa only [Int.add_zero] using
    (weightedEval_reference_of_zero_loop modSeventeenWeight (by decide +kernel) modSeventeenWeight_add
      (by decide +kernel) (reductionTrace (Fin 17)) w).symm

/-- The pruned evaluation modulo seventeen obeys the specialized skein
relation for arbitrary braids, including links. -/
theorem evalModSeventeen_skein (front back : BraidWord n) (i : Fin n) :
    evalModSeventeen (front ++ ⟨i,.positive⟩ :: back) -
        evalModSeventeen (front ++ ⟨i,.negative⟩ :: back) =
      8 * evalModSeventeen (front ++ back) := by
  simp only [evalModSeventeen_eq_reference]
  have factor : modSeventeenWeight 2 + modSeventeenWeight 2 = 8 := by decide +kernel
  rw [← factor]
  exact weightedEval_zero_loop_skein modSeventeenWeight (by decide +kernel)
    modSeventeenWeight_add (by decide +kernel) front back i

private def evenTerms (p : Polynomial) : Polynomial :=
  p.filter (fun term => decide (term.1%2 = 0))

private theorem coefficient_evenTerms (p : Polynomial) (e : Int) :
    coefficient (evenTerms p) e = if e%2 = 0 then coefficient p e else 0 := by
  induction p with
  | nil => simp [evenTerms, coefficient]
  | cons term p ih =>
    obtain ⟨d,a⟩ := term
    by_cases same : e = d
    · subst d
      by_cases even : e%2 = 0 <;>
        simp [evenTerms, coefficient, even] at ih ⊢ <;> omega
    · by_cases even : d%2 = 0 <;>
        simp [evenTerms, coefficient, even, same] at ih ⊢ <;> omega

private theorem modSeventeenWeight_eq_of_even (e : Int) (even : e%2 = 0) :
    modSeventeenWeight e =
      (Int.cast (minusOneWeight e) : Fin 17) + 4 * Int.cast (minusOneWeight (e-2)) := by
  have residue : e%8 = 0 ∨ e%8 = 2 ∨ e%8 = 4 ∨ e%8 = 6 := by omega
  rcases residue with h | h | h | h <;>
    unfold modSeventeenWeight minusOneWeight <;>
    rw [h, show (e-2)%8 = (e%8-2)%8 by omega, h] <;> decide +kernel

private theorem weightedEval_modSeventeen_even (p : Polynomial) (degrees : ∀ term ∈ p, term.1%2 = 0) :
    weightedEval modSeventeenWeight p =
      (Int.cast (weightedSum p minusOneWeight) : Fin 17) +
        4 * Int.cast (weightedSum p (fun e => minusOneWeight (e-2))) := by
  induction p with
  | nil =>
    change 0 = (Int.cast (0 : Int) : Fin 17) + 4 * Int.cast (0 : Int)
    rw [Ring.intCast_zero]
    decide +kernel
  | cons term p ih =>
    obtain ⟨e,a⟩ := term
    change (Int.cast a : Fin 17) * modSeventeenWeight e + weightedEval modSeventeenWeight p =
      Int.cast (a*minusOneWeight e + weightedSum p minusOneWeight) +
        4 * Int.cast (a*minusOneWeight (e-2) + weightedSum p (fun e => minusOneWeight (e-2)))
    rw [ih (fun term mem => degrees term (List.mem_cons_of_mem _ mem)),
      modSeventeenWeight_eq_of_even e (degrees (e,a) List.mem_cons_self)]
    simp only [Ring.intCast_add, Ring.intCast_mul]
    grind only

/-- Modulo seventeen, the parameter `A = 2` sends the imaginary unit to
`4`. The two integer coordinates recover the modular evaluator for every link. -/
theorem evalModSeventeen_eq_coordinates (w : BraidWord n) :
    evalModSeventeen w =
      (Int.cast (evalAtMinusOne w) : Fin 17) + 4 * Int.cast (evalAtMinusOneImaginary w) := by
  let p := ExactEvaluator.referencePolynomial ⟨n,w⟩
  have keep : coefficient p = coefficient (evenTerms p) := by
    funext e
    rw [coefficient_evenTerms]
    by_cases h : e%2 = 0
    · simp [h]
    · simp only [h, ite_false]
      rw [ExactEvaluator.referencePolynomial_correct]
      exact Khovanov.jonesCoefficient_eq_zero_of_odd _ e h
  rw [evalModSeventeen_eq_reference, evalAtMinusOne_eq_reference, evalAtMinusOneImaginary_eq_reference]
  change weightedEval _ p = Int.cast (weightedSum p minusOneWeight) +
    4 * Int.cast (weightedSum p (fun e => minusOneWeight (e-2)))
  rw [weightedEval_congr _ (congrFun keep), weightedSum_congr keep, weightedSum_congr keep]
  apply weightedEval_modSeventeen_even
  intro term mem
  exact of_decide_eq_true (List.mem_filter.mp mem).2

/-- On a knot closure, the modulo-seventeen test is the reduction of the
exact signed Jones specialization at `t = -1`. -/
theorem evalModSeventeen_eq_intCast {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) :
    evalModSeventeen w = (Int.cast (evalAtMinusOne w) : Fin 17) := by
  rw [evalModSeventeen_eq_coordinates, evalAtMinusOneImaginary_eq_zero_of_isKnot knot,
    Ring.intCast_zero, Semiring.mul_zero, Semiring.add_zero]

section TensorEvaluation

variable {K : Type} [CommRing K]

private theorem sumOver_scale (xs : List ι) (p : K) (f : ι → K) :
    sumOver xs (fun x => p * f x) = p * sumOver xs f := by
  simpa only [CommSemiring.mul_comm p] using sumOver_mul xs f p

private theorem sumOver_pairs (xs : List ι) (left right : ι → κ) (f : κ → K) :
    sumOver (xs.flatMap fun x => [left x, right x]) f =
      sumOver xs (fun x => f (left x)) + sumOver xs (fun x => f (right x)) := by
  induction xs with
  | nil => exact (Semiring.add_zero (0 : K)).symm
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, sumOver, List.foldr_cons] at ih ⊢
    rw [ih]
    grind only

private theorem cap_scale (a p : K) (i : Nat) (f : Tensor.Coloring → K) :
    Tensor.cap a i (fun s => p * f s) = fun s => p * Tensor.cap a i f s := by
  simpa only [Semiring.zero_mul, Semiring.add_zero] using
    Tensor.cap_linear a i p 0 f f

private theorem cap_sumOver (a : K) (i : Nat) (xs : List ι) (f : ι → Tensor.Coloring → K) :
    Tensor.cap a i (fun s => sumOver xs (fun x => f x s)) =
      fun s => sumOver xs (fun x => Tensor.cap a i (f x) s) := by
  induction xs with
  | nil => exact Tensor.cap_zero a i
  | cons x xs ih =>
    change Tensor.cap a i (fun s => f x s + sumOver xs (fun y => f y s)) =
      fun s => Tensor.cap a i (f x) s + sumOver xs (fun y => Tensor.cap a i (f y) s)
    have linear := Tensor.cap_linear a i 1 1 (f x) (fun s => sumOver xs (fun y => f y s))
    simp only [Semiring.one_mul] at linear
    rw [linear, ih]

private theorem markedTrace_sumOver (a : K) (n : Nat) (xs : List ι) (op : ι → Tensor.Operator K) :
    Tensor.markedTrace a n (fun f s => sumOver xs (fun x => op x f s)) =
      sumOver xs (fun x => Tensor.markedTrace a n (op x)) := by
  induction xs with
  | nil => exact Tensor.markedTrace_zero a n
  | cons x xs ih =>
    change Tensor.markedTrace a n (fun f s => op x f s + sumOver xs (fun y => op y f s)) =
      Tensor.markedTrace a n (op x) + sumOver xs (fun y => Tensor.markedTrace a n (op y))
    have linear := Tensor.markedTrace_linear a n 1 1 (op x)
      (fun f s => sumOver xs (fun y => op y f s))
    simp only [Semiring.one_mul] at linear
    rw [linear, ih]

private def bracketTensor (weight : Int → K) (w : BraidWord n) : Tensor.Operator K :=
  fun f => w.foldr (fun c g s =>
    weight c.sign.exponent * g s + weight (-c.sign.exponent) *
      Tensor.cap (weight 2) c.index.val g s) f

private def stateTensor (weight : Int → K) (state : Rows n × Int) : Tensor.Operator K :=
  fun f s => weight state.2 *
    Tensor.action (weight 2) (selectedCaps (state.1.map smoothingOfRow)) f s

private theorem bracketTensor_states (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (w : BraidWord n) (f : Tensor.Coloring → K) :
    bracketTensor weight w f = fun s => sumOver (bracketStates w) (fun x => stateTensor weight x f s) := by
  induction w with
  | nil =>
    funext s
    change f s = weight 0 * f s + 0
    rw [weightZero, Semiring.one_mul, Semiring.add_zero]
  | cons c w ih =>
    change (fun s => weight c.sign.exponent * bracketTensor weight w f s +
      weight (-c.sign.exponent) * Tensor.cap (weight 2) c.index.val (bracketTensor weight w f) s) = _
    rw [ih, cap_sumOver]
    funext s
    simp only [bracketStates, sumOver_pairs, ← sumOver_scale]
    congr 1
    · apply congrArg (sumOver (bracketStates w))
      funext state
      obtain ⟨rows,e⟩ := state
      change weight c.sign.exponent * stateTensor weight (rows,e) f s =
        weight (e+c.sign.exponent) *
          Tensor.action (weight 2) (selectedCaps (rows.map smoothingOfRow)) f s
      rw [weightAdd]
      unfold stateTensor
      grind only
    · apply congrArg (sumOver (bracketStates w))
      funext state
      obtain ⟨rows,e⟩ := state
      change weight (-c.sign.exponent) * Tensor.cap (weight 2) c.index.val
          (fun t => weight e * Tensor.action (weight 2) (selectedCaps (rows.map smoothingOfRow)) f t) s =
        weight (e-c.sign.exponent) * Tensor.cap (weight 2) c.index.val
          (Tensor.action (weight 2) (selectedCaps (rows.map smoothingOfRow)) f) s
      rw [cap_scale, Int.sub_eq_add_neg, weightAdd]
      grind only

private theorem bracketTensor_eq_tensorWord (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (loopZero : weight 2 + weight (-2) = 0)
    (w : BraidWord n) (f : Tensor.Coloring → K) :
    bracketTensor weight w f =
      fun s => weight (Khovanov.writhe w) * Tensor.tensorWord (weight 2) w f s := by
  induction w with
  | nil =>
    funext s
    change f s = weight 0 * f s
    rw [weightZero, Semiring.one_mul]
  | cons c w ih =>
    change (fun s => weight c.sign.exponent * bracketTensor weight w f s +
      weight (-c.sign.exponent) * Tensor.cap (weight 2) c.index.val (bracketTensor weight w f) s) = _
    rw [ih, cap_scale]
    funext s
    change _ = weight (c.sign.exponent + Khovanov.writhe w) *
      Tensor.unphasedCrossing (weight 2) c.sign c.index.val (Tensor.tensorWord (weight 2) w f) s
    rw [weightAdd]
    have pos : weight 1 * weight (-2) = weight (-1) := (weightAdd 1 (-2)).symm
    have neg : weight (-1) * weight 2 = weight 1 := (weightAdd (-1) 2).symm
    cases c.sign <;> simp only [Tensor.unphasedCrossing, Sign.exponent, reduceCtorEq,
      ite_true, ite_false] <;> grind only

private theorem zero_loop_square (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (loopZero : weight 2 + weight (-2) = 0) : weight 2 * weight 2 = -1 := by
  have inverse : weight 2 * weight (-2) = 1 := by rw [← weightAdd]; exact weightZero
  grind only

/-- Every zero-loop specialization of the normalized Jones polynomial is
the marked trace of the tensor braid action with its writhe phase. -/
theorem weightedEval_eq_markedTensor (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (loopZero : weight 2 + weight (-2) = 0) (w : BraidWord n) :
    weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,w⟩) =
      Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * weight (-2*Khovanov.writhe w) *
        Tensor.markedTrace (weight 2) n (Tensor.tensorWord (weight 2) w) := by
  have square := zero_loop_square weight weightZero weightAdd loopZero
  let trace := Tensor.closureTrace (weight 2) square
  have traceState (state : Rows n × Int) :
      Tensor.markedTrace (weight 2) n (stateTensor weight state) = operatorWeight weight trace state := by
    let op := Tensor.action (weight 2) (selectedCaps (state.1.map smoothingOfRow))
    change Tensor.markedTrace (weight 2) n (fun f s => weight state.2 * op f s) =
      weight state.2 * Tensor.markedTrace (weight 2) n op
    simpa only [Semiring.zero_mul, Semiring.add_zero]
      using Tensor.markedTrace_linear (weight 2) n (weight state.2) 0
        op (fun _ _ => 0)
  have sum :
      Tensor.markedTrace (weight 2) n (bracketTensor weight w) =
        sumOver (bracketStates w) (operatorWeight weight trace) := by
    rw [funext (bracketTensor_states weight weightZero weightAdd w), markedTrace_sumOver]
    simp only [traceState]
  have phase :
      Tensor.markedTrace (weight 2) n (bracketTensor weight w) =
        weight (Khovanov.writhe w) * Tensor.markedTrace (weight 2) n (Tensor.tensorWord (weight 2) w) := by
    rw [funext (bracketTensor_eq_tensorWord weight weightZero weightAdd loopZero w)]
    simpa only [Semiring.zero_mul, Semiring.add_zero] using
      Tensor.markedTrace_linear (weight 2) n (weight (Khovanov.writhe w)) 0
        (Tensor.tensorWord (weight 2) w) (fun _ _ => 0)
  rw [weightedEval_reference_of_zero_loop weight weightZero weightAdd loopZero trace, ← sum, phase,
    ← Semiring.mul_assoc _ (weight (Khovanov.writhe w)), Semiring.mul_assoc _ (weight (-3*_)),
    ← weightAdd, show -3*Khovanov.writhe w + Khovanov.writhe w = -2*Khovanov.writhe w by omega]

/-- The normalized Jones specialization at zero loop value is the marked
trace of the occupation-basis Fox action, with its writhe phase. -/
theorem weightedEval_eq_markedExteriorFox (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (loopZero : weight 2 + weight (-2) = 0) (w : BraidWord n) :
    weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,w⟩) =
      Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * weight (-2*Khovanov.writhe w) *
        Tensor.markedTrace (weight 2) n (Tensor.exteriorFoxWord w) := by
  rw [weightedEval_eq_markedTensor weight weightZero weightAdd loopZero,
    Tensor.markedTrace_tensorWord_eq_exteriorFox (weight 2)
      (zero_loop_square weight weightZero weightAdd loopZero)]

/-- The zero-loop Jones specialization is the bordered determinant of
the unreduced Fox fixed-color equations, multiplied by its scalar phase. -/
theorem weightedEval_eq_borderedFoxDeterminant (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (loopZero : weight 2 + weight (-2) = 0) (w : BraidWord n) :
    weightedEval weight (ExactEvaluator.referencePolynomial ⟨n,w⟩) =
      Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * weight (-2*Khovanov.writhe w) *
        ((weight 2)^n * Tensor.borderedFoxDeterminant K w) := by
  rw [weightedEval_eq_markedExteriorFox weight weightZero weightAdd loopZero,
    Tensor.markedTrace_exteriorFox_eq_borderedDeterminant]

end TensorEvaluation

/-- The modulo-seventeen cap-word evaluator agrees with the bordered
Fox determinant with the same writhe phase. -/
theorem evalModSeventeen_eq_borderedFoxDeterminant (w : BraidWord n) :
    evalModSeventeen w =
      Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * modSeventeenWeight (-2*Khovanov.writhe w) *
        ((4 : Fin 17)^n * Tensor.borderedFoxDeterminant (Fin 17) w) := by
  rw [evalModSeventeen_eq_reference, weightedEval_eq_borderedFoxDeterminant modSeventeenWeight
    (by decide +kernel) modSeventeenWeight_add (by decide +kernel)]
  rfl

/-- Every unit-Jones braid has nonzero bordered Fox determinant
modulo seventeen. -/
theorem borderedFoxDeterminant_ne_zero_mod_seventeen_of_unitJones (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    Tensor.borderedFoxDeterminant (Fin 17) w ≠ 0 := by
  intro zero
  have equal := (evalModSeventeen_of_unitJones w unit).symm.trans
    (evalModSeventeen_eq_borderedFoxDeterminant w)
  rw [zero, Semiring.mul_zero, Semiring.mul_zero] at equal
  exact (by decide +kernel : (1 : Fin 17) ≠ 0) equal

end Jones.TemperleyLiebZero
