import Proofs.TemperleyLiebZeroTrace
import Proofs.SparseLaurentRingEvaluation
import Proofs.ExactJonesEvaluator
import Proofs.JonesMarkovInvariance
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

private theorem weightedSum_loop_zero (p : Polynomial) (shift : Int) :
    weightedSum (timesLoop p) (fun k => minusOneWeight (k+shift)) = 0 := by
  rw [timesLoop, weightedSum_addShift, weightedSum_addShift]
  change 0 + (-1) * weightedSum p (fun k => minusOneWeight (k+2+shift)) +
    (-1) * weightedSum p (fun k => minusOneWeight (k+(-2)+shift)) = 0
  have cancel : weightedSum p (fun k => minusOneWeight (k+2+shift)) =
      -weightedSum p (fun k => minusOneWeight (k+(-2)+shift)) := by
    induction p with
    | nil => rfl
    | cons term p ih =>
      obtain ⟨e, c⟩ := term
      simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [show e+2+shift = e+(-2)+shift+4 by omega, minusOneWeight_add_four, ih, Int.mul_neg]
      omega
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

/-- Evaluate the normalized Jones coefficients at `t = -1` over the
integers. Reduce each new cap word and skip branches that reduce to zero. -/
def evalAtMinusOne (w : BraidWord n) : Int :=
  let wr := Khovanov.writhe w
  Khovanov.paritySign wr * accumulateWeight minusOneWeight w [] (-3*wr)

/-- The integer cap-word evaluator computes the same specialization as
summing the exact normalized Laurent coefficients. -/
theorem evalAtMinusOne_eq_reference (w : BraidWord n) :
    evalAtMinusOne w = weightedSum (ExactEvaluator.referencePolynomial ⟨n,w⟩) minusOneWeight := by
  let shift := -3*Khovanov.writhe w
  let sign := Khovanov.paritySign (Khovanov.writhe w)
  change sign * accumulateWeight minusOneWeight w [] shift =
    weightedSum (addShift [] ((bracketStates w).foldl addState []) shift sign) minusOneWeight
  rw [accumulateWeight_eq_operatorWeight]
  rw [weightedSum_addShift, weightedSum_states_minusOne]
  change sign * _ = 0 + sign*(0+_)
  rw [Int.zero_add, Int.zero_add]
  congr 1
  rw [sum_operatorWeight_eq]

/-- The integer cap-word evaluation is invariant under Markov moves. -/
theorem evalAtMinusOne_markov {b c : Braid} (equivalent : MarkovEquivalent b c) :
    evalAtMinusOne b.word = evalAtMinusOne c.word := by
  cases b
  cases c
  rw [evalAtMinusOne_eq_reference, evalAtMinusOne_eq_reference]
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

private def multipleOfFourTerms (p : Polynomial) : Polynomial :=
  p.filter (fun term => decide (term.1%4 = 0))

private theorem coefficient_multipleOfFourTerms (p : Polynomial) (e : Int) :
    coefficient (multipleOfFourTerms p) e = if e%4 = 0 then coefficient p e else 0 := by
  induction p with
  | nil => simp [multipleOfFourTerms, coefficient]
  | cons term p ih =>
    obtain ⟨d,a⟩ := term
    by_cases same : e = d
    · subst d
      by_cases multiple : e%4 = 0 <;>
        simp [multipleOfFourTerms, coefficient, multiple] at ih ⊢ <;> omega
    · by_cases multiple : d%4 = 0 <;>
        simp [multipleOfFourTerms, coefficient, multiple, same] at ih ⊢ <;> omega

private theorem modSeventeenWeight_eq_of_four (e : Int) (multiple : e%4 = 0) :
    modSeventeenWeight e = (Int.cast (minusOneWeight e) : Fin 17) := by
  have residue : e%8 = 0 ∨ e%8 = 4 := by omega
  rcases residue with h | h <;>
    unfold modSeventeenWeight minusOneWeight <;> rw [h] <;> decide +kernel

private theorem cast_weightedSum_four (p : Polynomial)
    (degrees : ∀ term ∈ p, term.1%4 = 0) :
    (Int.cast (weightedSum p minusOneWeight) : Fin 17) = weightedEval modSeventeenWeight p := by
  induction p with
  | nil => simp [weightedSum, Ring.intCast_zero]
  | cons term p ih =>
    obtain ⟨e,a⟩ := term
    change Int.cast (a*minusOneWeight e + weightedSum p minusOneWeight) =
      (Int.cast a : Fin 17)*modSeventeenWeight e + weightedEval modSeventeenWeight p
    rw [Ring.intCast_add, Ring.intCast_mul, ih (fun term mem => degrees term (List.mem_cons_of_mem _ mem)),
      modSeventeenWeight_eq_of_four e (degrees (e,a) List.mem_cons_self)]

/-- On a knot closure, the modulo-seventeen test is the reduction of the
exact signed Jones specialization at `t = -1`. -/
theorem evalModSeventeen_eq_intCast {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) :
    evalModSeventeen w = (Int.cast (evalAtMinusOne w) : Fin 17) := by
  let p := ExactEvaluator.referencePolynomial ⟨n,w⟩
  have keep : coefficient p = coefficient (multipleOfFourTerms p) := by
    funext e
    rw [coefficient_multipleOfFourTerms]
    by_cases h : e%4 = 0
    · simp [h]
    · simp only [h, ite_false]
      rw [ExactEvaluator.referencePolynomial_correct]
      exact Khovanov.Adequacy.jonesCoefficient_eq_zero_of_not_multiple_of_four _ knot e h
  rw [evalModSeventeen_eq_reference, evalAtMinusOne_eq_reference]
  change weightedEval _ p = Int.cast (weightedSum p minusOneWeight)
  rw [weightedEval_congr _ (congrFun keep), weightedSum_congr keep]
  symm
  apply cast_weightedSum_four
  intro term mem
  exact of_decide_eq_true (List.mem_filter.mp mem).2

end Jones.TemperleyLiebZero
