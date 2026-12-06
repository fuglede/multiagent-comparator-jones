import Proofs.TemperleyLiebZeroTrace
import Proofs.SparseLaurentRingEvaluation
import Proofs.ExactJonesEvaluator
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
  exact congrSum _ (fun s hs => bracketStates_smoothing hs)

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

/-- The normalized Jones value at bracket parameter two modulo seventeen,
computed from cap-word reductions at any width. -/
def evalModSeventeen (w : BraidWord n) : Fin 17 :=
  Int.cast (Khovanov.paritySign (Khovanov.writhe w)) * modSeventeenWeight (-3*Khovanov.writhe w) *
    sumOver (bracketStates w) (operatorWeight modSeventeenWeight (reductionTrace (Fin 17)))

/-- A unit Jones polynomial passes the computable modulo-seventeen test. -/
theorem evalModSeventeen_of_unitJones (w : BraidWord n)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : evalModSeventeen w = 1 :=
  unitJones_trace_mod_seventeen (reductionTrace (Fin 17)) w unit

end Jones.TemperleyLiebZero