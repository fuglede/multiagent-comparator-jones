import Proofs.BracketTanglePairing
import Proofs.TwoStrandLoops

/-!
# The two-strand bracket in the challenge conventions

Decompose each state into its boundary matching and its internal circle
factors. The vertical closure trace recovers the normalized coefficient
function in `Statement.lean`.
-/

namespace Jones.TL₂

open Jones.TwoStrand (smoothingRows cupCount smoothing_componentCount)

private abbrev State := List Bool × Int

private def smoothCrossing (s : Int) (state : State) : List State :=
  [(false :: state.1, state.2 + s), (true :: state.1, state.2 - s)]

private def smoothingStates : BraidWord 1 → List State
  | [] => [([], 0)]
  | c :: w => (smoothingStates w).flatMap (smoothCrossing c.sign.exponent)

private theorem bracketStates_eq (w : BraidWord 1) :
    bracketStates w =
      (smoothingStates w).map (fun state => (smoothingRows state.1, state.2)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [bracketStates, ih, smoothingStates, List.map_flatMap, List.flatMap_map]
    have indexZero : c.index = 0 := by
      apply Fin.ext
      have hi := c.index.isLt
      omega
    simp [smoothCrossing, smoothingRows, indexZero]

private def throughTerm (state : State) (e : Int) : Int :=
  if cupCount state.1 = 0 then oneCoefficient (e - state.2) else 0

private def capCupTerm (state : State) (e : Int) : Int :=
  if cupCount state.1 = 0 then 0
  else loopPowerCoefficient (cupCount state.1 - 1) (e - state.2)

private def sumTerms (states : List State) (term : State → Int → Int) (e : Int) : Int :=
  (states.map fun state => term state e).sum

private def stateVector (states : List State) : Vector (Int → Int) :=
  ⟨sumTerms states throughTerm, sumTerms states capCupTerm⟩

/-- The two Laurent coefficient functions of the open braid bracket. -/
def braidVector (w : BraidWord 1) : Vector (Int → Int) := stateVector (smoothingStates w)

private def closedTerm (state : State) (e : Int) : Int :=
  loopPowerCoefficient (componentCount (smoothingRows state.1) - 1) (e - state.2)

private theorem throughClosure_stateVector (states : List State) (e : Int) :
    throughClosure (stateVector states) e = sumTerms states closedTerm e := by
  induction states with
  | nil => simp [throughClosure, stateVector, mulDelta, sumTerms]
  | cons state states ih =>
    simp only [throughClosure, stateVector, mulDelta, sumTerms] at ih
    simp only [throughClosure, stateVector, mulDelta, sumTerms, List.map_cons, List.sum_cons]
    have term : -throughTerm state (e - 2) - throughTerm state (e + 2) + capCupTerm state e =
        closedTerm state e := by
      by_cases h : cupCount state.1 = 0
      · simp [throughTerm, capCupTerm, closedTerm, smoothing_componentCount, h,
          loopPowerCoefficient]
        rw [show e - 2 - state.2 = e - state.2 - 2 by omega,
          show e + 2 - state.2 = e - state.2 + 2 by omega]
      · simp [throughTerm, capCupTerm, closedTerm, smoothing_componentCount, h]
    omega

/-- The writhe of a diagram given by an oriented braid word. -/
def writhe {n : Nat} (w : BraidWord n) : Int := (w.map fun c => c.sign.exponent).sum

theorem writhe_append {n : Nat} (v w : BraidWord n) :
    writhe (v ++ w) = writhe v + writhe w := by
  simp [writhe]

/-- Closing a braid's vector and applying the writhe correction gives its Jones polynomial. -/
theorem jonesCoefficient_eq (w : BraidWord 1) :
    jonesCoefficient ⟨1, w⟩ = normalize (writhe w) (throughClosure (braidVector w)) := by
  funext e
  simp only [jonesCoefficient, normalize, writhe, braidVector, throughClosure_stateVector,
    sumTerms, bracketStates_eq, List.map_map, Function.comp_def, closedTerm]
  rfl

private theorem capCupTerm_prepend (state : State) (e : Int) :
    capCupTerm (true :: state.1, state.2) e =
      throughTerm state e + mulDelta (capCupTerm state) e := by
  cases h : cupCount state.1 with
  | zero =>
    simp [capCupTerm, throughTerm, mulDelta, h, loopPowerCoefficient]
  | succ k =>
    simp [capCupTerm, throughTerm, mulDelta, h, loopPowerCoefficient]
    rw [show e - 2 - state.2 = e - state.2 - 2 by omega,
      show e + 2 - state.2 = e - state.2 + 2 by omega]

private theorem capCupClosure_stateVector (states : List State) (e : Int) :
    capCupClosure (stateVector states) e =
      sumTerms states (fun state => closedTerm (true :: state.1, state.2)) e := by
  induction states with
  | nil => simp [capCupClosure, stateVector, mulDelta, sumTerms]
  | cons state states ih =>
    simp only [capCupClosure, stateVector, mulDelta, sumTerms] at ih
    simp only [capCupClosure, stateVector, mulDelta, sumTerms, List.map_cons, List.sum_cons]
    have stateEq := capCupTerm_prepend state e
    have hclosed : capCupTerm (true :: state.1, state.2) e =
        closedTerm (true :: state.1, state.2) e := by
      simp [capCupTerm, closedTerm, smoothing_componentCount]
    simp only [mulDelta] at stateEq
    omega

/-- The second basis probe closes the smoothed diagram after stacking one cap-cup row. -/
theorem capCupClosure_braidVector (w : BraidWord 1) (e : Int) :
    capCupClosure (braidVector w) e =
      ((bracketStates w).map fun (rows, s) =>
        loopPowerCoefficient (componentCount ((0, .capCup) :: rows) - 1) (e - s)).sum := by
  rw [bracketStates_eq, braidVector, capCupClosure_stateVector, List.map_map]
  rfl

/-- Stack one crossing of sign exponent `s`. Its smoothings have weights
`A^s` and `A^(-s)`. -/
def prependCrossing (s : Int) (x : Vector (Int → Int)) : Vector (Int → Int) :=
  ⟨fun e => x.through (e - s),
   fun e => x.capCup (e - s) + capCupClosure x (e + s)⟩

private theorem stateVector_smoothCrossing (s : Int) (states : List State) :
    stateVector (states.flatMap (smoothCrossing s)) = prependCrossing s (stateVector states) := by
  apply Vector.ext
  · funext e
    change sumTerms (states.flatMap (smoothCrossing s)) throughTerm e = sumTerms states throughTerm (e - s)
    induction states with
    | nil => rfl
    | cons state states ih =>
      simp only [List.flatMap_cons, smoothCrossing, List.cons_append, List.nil_append,
        sumTerms, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [throughTerm, show e - (state.2 + s) = e - s - state.2 by omega] <;> rfl
  · funext e
    change sumTerms (states.flatMap (smoothCrossing s)) capCupTerm e =
      sumTerms states capCupTerm (e - s) +
        (sumTerms states throughTerm (e + s) + mulDelta (sumTerms states capCupTerm) (e + s))
    induction states with
    | nil => rfl
    | cons state states ih =>
      simp only [List.flatMap_cons, smoothCrossing, List.cons_append, List.nil_append,
        sumTerms, List.map_cons, List.sum_cons, mulDelta] at ih ⊢
      have vertical : capCupTerm (false :: state.1, state.2 + s) e = capCupTerm state (e - s) := by
        simp [capCupTerm, show e - (state.2 + s) = e - s - state.2 by omega] <;> rfl
      have cap : capCupTerm (true :: state.1, state.2 - s) e =
          throughTerm state (e + s) + mulDelta (capCupTerm state) (e + s) := by
        rw [capCupTerm_prepend (state.1, state.2 - s)]
        simp only [mulDelta]
        have shift (d : Int) : e + d - (state.2 - s) = e + s + d - state.2 := by omega
        simp only [throughTerm, capCupTerm, shift,
          show e - (state.2 - s) = e + s - state.2 by omega,
          show e - 2 - (state.2 - s) = e + s - 2 - state.2 by omega]
      simp only [mulDelta] at cap
      rw [vertical, cap, ih]
      omega

theorem braidVector_cons (c : Crossing 1) (w : BraidWord 1) :
    braidVector (c :: w) = prependCrossing c.sign.exponent (braidVector w) :=
  stateVector_smoothCrossing _ _

/-- Equality of bracket vectors survives every two-strand braid context. -/
theorem braidVector_prefix_eq (context w w' : BraidWord 1) (h : braidVector w = braidVector w') :
    braidVector (context ++ w) = braidVector (context ++ w') := by
  induction context with
  | nil => exact h
  | cons c context ih => simp only [List.cons_append, braidVector_cons, ih]

/-- Bracket-equivalent replacements preserve the normalized Jones polynomial
when the oriented closures have equal writhe. -/
theorem jonesCoefficient_prefix_eq (context w w' : BraidWord 1)
    (h : braidVector w = braidVector w') (hw : writhe w = writhe w') :
    jonesCoefficient ⟨1, context ++ w⟩ = jonesCoefficient ⟨1, context ++ w'⟩ := by
  rw [jonesCoefficient_eq, jonesCoefficient_eq, braidVector_prefix_eq _ _ _ h,
    writhe_append, writhe_append, hw]

private theorem loopPowerCoefficient_eq_zero_above (n : Nat) (e : Int)
    (h : 2 * (n : Int) < e) : loopPowerCoefficient n e = 0 := by
  induction n generalizing e with
  | zero =>
    have ne : e ≠ 0 := by omega
    simp [loopPowerCoefficient, oneCoefficient, ne]
  | succ n ih =>
    rw [loopPowerCoefficient, ih (e - 2) (by omega), ih (e + 2) (by omega)]
    rfl

private theorem sumTerms_boundedAbove (states : List State) (term : State → Int → Int)
    (h : ∀ state ∈ states, BoundedAbove (term state)) : BoundedAbove (sumTerms states term) := by
  induction states with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons state states ih =>
    have h' := ih (fun s hs => h s (by simp [hs]))
    obtain ⟨b, hb⟩ := h state (by simp)
    obtain ⟨b', hb'⟩ := h'
    refine ⟨max b b', fun e he => ?_⟩
    have hz := hb e (Int.lt_of_le_of_lt (Int.le_max_left ..) he)
    have hz' := hb' e (Int.lt_of_le_of_lt (Int.le_max_right ..) he)
    change term state e + sumTerms states term e = 0
    rw [hz, hz']
    rfl

theorem braidVector_through_boundedAbove (w : BraidWord 1) :
    BoundedAbove (braidVector w).through := by
  apply sumTerms_boundedAbove
  intro state _
  refine ⟨state.2, fun e he => ?_⟩
  have ne : e - state.2 ≠ 0 := by omega
  simp [throughTerm, oneCoefficient, ne]

theorem braidVector_capCup_boundedAbove (w : BraidWord 1) :
    BoundedAbove (braidVector w).capCup := by
  apply sumTerms_boundedAbove
  intro state _
  refine ⟨state.2 + 2 * ((cupCount state.1 - 1 : Nat) : Int), fun e he => ?_⟩
  rw [capCupTerm, loopPowerCoefficient_eq_zero_above _ _ (by omega)]
  simp

/-- Equality of the two framed basis closures is equivalent to equality of the open braid bracket. -/
theorem braidVector_eq_iff_basis_closures_eq (w w' : BraidWord 1) :
    braidVector w = braidVector w' ↔
      throughClosure (braidVector w) = throughClosure (braidVector w') ∧
        capCupClosure (braidVector w) = capCupClosure (braidVector w') := by
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hThrough, hCapCup⟩
    exact eq_of_basis_closure_eq _ _ (braidVector_through_boundedAbove w)
      (braidVector_capCup_boundedAbove w) (braidVector_through_boundedAbove w')
      (braidVector_capCup_boundedAbove w') hThrough hCapCup

theorem throughClosure_prependCrossing (s : Int) (x : Vector (Int → Int)) (e : Int) :
    throughClosure (prependCrossing s x) e =
      throughClosure x (e - s) + capCupClosure x (e + s) := by
  simp [throughClosure, prependCrossing, mulDelta]
  rw [show e - 2 - s = e - s - 2 by omega, show e + 2 - s = e - s + 2 by omega]
  omega

/-- A through closure and a through closure with one added crossing separate braid
brackets. The crossing test is a triangular change from the cap-cup probe. -/
theorem braidVector_eq_of_closures_with_crossing (c : Crossing 1) (w w' : BraidWord 1)
    (h : throughClosure (braidVector w) = throughClosure (braidVector w'))
    (hc : throughClosure (braidVector (c :: w)) = throughClosure (braidVector (c :: w'))) :
    braidVector w = braidVector w' := by
  apply (braidVector_eq_iff_basis_closures_eq w w').mpr
  refine ⟨h, ?_⟩
  funext e
  have he := congrFun hc (e - c.sign.exponent)
  rw [braidVector_cons, braidVector_cons, throughClosure_prependCrossing,
    throughClosure_prependCrossing, h, Int.sub_add_cancel] at he
  omega

/-- The empty braid is the through matching with coefficient one. -/
theorem braidVector_nil : braidVector [] = ⟨oneCoefficient, fun _ => 0⟩ := by
  apply Vector.ext <;> funext e <;>
    simp [braidVector, smoothingStates, stateVector, sumTerms, throughTerm, capCupTerm]

/-- Stacking two positive crossings gives `A² I + (1 - A⁻⁴) E`. -/
theorem braidVector_positive_square (c : Crossing 1) (hs : c.sign = .positive) :
    braidVector [c, c] =
      ⟨fun e => oneCoefficient (e - 2), fun e => oneCoefficient e - oneCoefficient (e + 4)⟩ := by
  rw [braidVector_cons, braidVector_cons, braidVector_nil, hs]
  apply Vector.ext <;> funext e
  · simp [prependCrossing, Sign.exponent, show e - 1 - 1 = e - 2 by omega]
  · simp [prependCrossing, capCupClosure, mulDelta, Sign.exponent]
    rw [show e + 1 - 2 + 1 = e by omega, show e + 1 + 2 + 1 = e + 4 by omega]
    omega

end Jones.TL₂
