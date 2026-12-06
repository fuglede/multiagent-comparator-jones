import Proofs.FourStrandFoldedReciprocity
import Proofs.SparseLaurentSeparation
import Proofs.ClosurePermutation
import Proofs.ArtinWord

/-!
# Four-strand necessary conditions for unit Jones polynomial

Represent the two reduced Burau traces by Laurent polynomials in the
Burau parameter. The rational bracket trace formula determines the
loop-weighted trace polynomial by Laurent interpolation. Its first
derivative at minus one and its value at four give separate constraints.
-/

namespace Jones.TL₄

open SparseLaurent

private abbrev PolyColumn := Fin 3 → Polynomial

private def polyBasis (i j : Fin 3) : Polynomial := if j = i then [(0, 1)] else []

private def polyCrossing (c : Crossing 3) (u : PolyColumn) (j : Fin 3) : Polynomial :=
  if j = c.index then
    let left := if j.val = 0 then [] else if j.val = 1 then u 0 else u 1
    let right := if j.val = 2 then [] else if j.val = 1 then u 2 else u 1
    match c.sign with
    | .positive => addShift (addShift right left 1 1) (u j) 1 (-1)
    | .negative => addShift (addShift left right (-1) 1) (u j) (-1) (-1)
  else u j

private def polyWord : BraidWord 3 → PolyColumn → PolyColumn
  | [], u => u
  | c :: w, u => polyCrossing c (polyWord w u)

private theorem evaluate_polyBasis (t : Rat) (i : Fin 3) :
    (fun j => evaluate t (polyBasis i j)) = supported i (1 : Rat) := by
  funext j
  by_cases h : j = i <;> simp [polyBasis, supported, h, evaluate, Rat.add_zero, Rat.mul_one]

private def polyCrossingFolded (c : Crossing 2) (u : Column2 Polynomial) : Column2 Polynomial :=
  if c.index.val = 0 then
    match c.sign with
    | .positive => fun
      | .parallel => addShift (u .nested) (u .parallel) 1 (-1)
      | .nested => u .nested
    | .negative => fun
      | .parallel => addShift (addShift [] (u .nested) (-1) 1) (u .parallel) (-1) (-1)
      | .nested => u .nested
  else
    match c.sign with
    | .positive => fun
      | .parallel => u .parallel
      | .nested => addShift (addShift [] (u .parallel) 1 1) (u .nested) 1 (-1)
    | .negative => fun
      | .parallel => u .parallel
      | .nested => addShift (u .parallel) (u .nested) (-1) (-1)

private def polyWordFolded : BraidWord 3 → Column2 Polynomial → Column2 Polynomial
  | [], u => u
  | c :: w, u => polyCrossingFolded (foldCrossing c) (polyWordFolded w u)

/-- Laurent polynomial for the three-dimensional Burau trace. -/
def standardTracePolynomial (w : BraidWord 3) : Polynomial :=
  addShift (addShift (polyWord w (polyBasis 0) 0) (polyWord w (polyBasis 1) 1) 0 1)
    (polyWord w (polyBasis 2) 2) 0 1

private def polyBasis2 (i j : Pairing) : Polynomial := if j = i then [(0, 1)] else []

/-- Laurent polynomial for the folded two-dimensional Burau trace. -/
def foldedTracePolynomial (w : BraidWord 3) : Polynomial :=
  addShift (polyWordFolded w (polyBasis2 .parallel) .parallel)
    (polyWordFolded w (polyBasis2 .nested) .nested) 0 1

section GeneralEvaluation
attribute [local instance] Lean.Grind.Ring.intCast

open Lean.Grind

variable {K : Type} [CommRing K] (eval : Polynomial → K) (weight : Int → K)
variable (zeroEval : eval [] = 0)
variable (shiftEval : ∀ p q d c, eval (addShift p q d c) = eval p + (Int.cast (R := K) c)*weight d*eval q)

include zeroEval shiftEval in
private theorem evaluate_polyCrossing_by (c : Crossing 3) (u : PolyColumn) (j : Fin 3) :
    eval (polyCrossing c u j) =
      burauGenerator (weight 1) (weight (-1)) c (fun k => eval (u k)) j := by
  obtain ⟨index, sign⟩ := c
  by_cases same : j = index
  · subst index
    rcases fin_three j with rfl | rfl | rfl <;> cases sign <;>
      simp [polyCrossing, burauGenerator, shiftEval, zeroEval, Ring.intCast_neg, Ring.intCast_one] <;> grind
  · simp [polyCrossing, burauGenerator, same]

include zeroEval shiftEval in
private theorem evaluate_polyCrossingFolded_by (c : Crossing 2) (u : Column2 Polynomial) :
    (fun j => eval (polyCrossingFolded c u j)) =
      burauGenerator2 (weight 1) (weight (-1)) c (fun j => eval (u j)) := by
  obtain ⟨index, sign⟩ := c
  funext j
  by_cases z : index.val = 0 <;> cases sign <;> cases j <;>
    simp [polyCrossingFolded, burauGenerator2, z, shiftEval, zeroEval, Ring.intCast_neg,
      Ring.intCast_one] <;> grind

include zeroEval shiftEval in
private theorem evaluate_polyWord_by (w : BraidWord 3) (u : PolyColumn) :
    (fun j => eval (polyWord w u j)) =
      burauWord (weight 1) (weight (-1)) w (fun j => eval (u j)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    rw [polyWord, evaluate_polyCrossing_by eval weight zeroEval shiftEval, ih, burauWord]

include zeroEval shiftEval in
private theorem evaluate_polyWordFolded_by (w : BraidWord 3) (u : Column2 Polynomial) :
    (fun j => eval (polyWordFolded w u j)) =
      foldedBurauWord (weight 1) (weight (-1)) w (fun j => eval (u j)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [polyWordFolded, evaluate_polyCrossingFolded_by eval weight zeroEval shiftEval, ih, foldedBurauWord]

include zeroEval shiftEval in
/-- A Laurent evaluation compatible with monomial shifts specializes both
Burau trace polynomials over its coefficient ring. -/
theorem evaluate_tracePolynomials_by (oneEval : eval [(0, 1)] = 1) (weightZero : weight 0 = 1)
    (w : BraidWord 3) :
    eval (standardTracePolynomial w) = standardBurauTrace (weight 1) (weight (-1)) w ∧
      eval (foldedTracePolynomial w) = foldedBurauTrace (weight 1) (weight (-1)) w := by
  have b3 (i : Fin 3) : (fun j => eval (polyBasis i j)) = supported i 1 := by
    funext j
    by_cases h : j = i <;> simp [polyBasis, supported, h, oneEval, zeroEval]
  have b2 (i : Pairing) : (fun j => eval (polyBasis2 i j)) = supported i 1 := by
    funext j
    by_cases h : j = i <;> simp [polyBasis2, supported, h, oneEval, zeroEval]
  have h3 (i j : Fin 3) := congrFun (evaluate_polyWord_by eval weight zeroEval shiftEval w (polyBasis i)) j
  have h2 (i j : Pairing) := congrFun (evaluate_polyWordFolded_by eval weight zeroEval shiftEval w (polyBasis2 i)) j
  simp only [b3] at h3
  simp only [b2] at h2
  constructor
  · simp [standardTracePolynomial, shiftEval, weightZero, h3, standardBurauTrace, Ring.intCast_one, Semiring.one_mul]
  · simp [foldedTracePolynomial, shiftEval, weightZero, h2, foldedBurauTrace, Ring.intCast_one, Semiring.one_mul]

end GeneralEvaluation

private theorem evaluate_polyWord (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) (u : PolyColumn) :
    (fun j => evaluate t (polyWord w u j)) = burauWord t t⁻¹ w (fun j => evaluate t (u j)) := by
  simpa only [Rat.zpow_one, Lean.Grind.Field.zpow_neg_one] using
    evaluate_polyWord_by (evaluate t) (fun d => t^d) rfl (evaluate_addShift t ht) w u

private theorem evaluate_tracePolynomials (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    evaluate t (standardTracePolynomial w) = standardBurauTrace t t⁻¹ w ∧
      evaluate t (foldedTracePolynomial w) = foldedBurauTrace t t⁻¹ w := by
  have one : evaluate t [(0, 1)] = 1 := by simp [evaluate, Rat.zpow_zero, Rat.mul_one, Rat.add_zero]
  simpa only [Rat.zpow_one, Lean.Grind.Field.zpow_neg_one] using
    evaluate_tracePolynomials_by (evaluate t) (fun d => t^d) rfl (evaluate_addShift t ht)
      one (Rat.zpow_zero t) w

theorem evaluate_standardTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    evaluate t (standardTracePolynomial w) = standardBurauTrace t t⁻¹ w :=
  (evaluate_tracePolynomials t ht w).1

theorem evaluate_foldedTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    evaluate t (foldedTracePolynomial w) = foldedBurauTrace t t⁻¹ w :=
  (evaluate_tracePolynomials t ht w).2

/-- The loop-weighted four-strand trace after removing the writhe factor. -/
def loopWeightedTracePolynomial (w : BraidWord 3) : Polynomial :=
  let base : Polynomial := [(-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1)]
  let p := standardTracePolynomial w
  addShift (addShift (addShift (addShift base p (-1) 1) p 0 1) p 1 1)
    (foldedTracePolynomial w) 0 1

/-- The number of positive crossings of a four-strand word. -/
def positiveCrossingCount (w : BraidWord 3) : Nat := w.countP fun c => c.sign == .positive

/-- The number of negative crossings of a four-strand word. -/
def negativeCrossingCount (w : BraidWord 3) : Nat := w.countP fun c => c.sign == .negative

theorem length_eq_crossingCounts (w : BraidWord 3) :
    w.length = positiveCrossingCount w + negativeCrossingCount w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases h : c.sign <;>
      simp [positiveCrossingCount, negativeCrossingCount, h] at ih ⊢ <;> omega

theorem writhe_eq_crossingCounts (w : BraidWord 3) :
    writhe w = (positiveCrossingCount w : Int) - (negativeCrossingCount w : Int) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change c.sign.exponent + writhe w = _
    cases h : c.sign <;>
      simp [positiveCrossingCount, negativeCrossingCount, h, Sign.exponent] at ih ⊢ <;>
      omega

private theorem supportedIn_widen {p : Polynomial} {lo hi lo' hi' : Int}
    (h : SupportedIn p lo hi) (left : lo' ≤ lo) (right : hi ≤ hi') : SupportedIn p lo' hi' :=
  fun e outside => h e (by omega)

private theorem supportedIn_addShift {p q : Polynomial} {lo hi lo' hi' d c : Int}
    (hp : SupportedIn p lo hi) (hq : SupportedIn q lo' hi')
    (left : lo ≤ lo'+d) (right : hi'+d ≤ hi) : SupportedIn (addShift p q d c) lo hi := by
  intro e outside
  rw [coefficient_addShift, hp e outside, hq (e-d) (by omega)]
  simp

private theorem supportedIn_pure (a : Int) :
    SupportedIn [(0,a)] 0 0 := by
  intro e outside
  have ne : e ≠ 0 := by omega
  simp [coefficient, ne]

private theorem supportedIn_empty (lo hi : Int) : SupportedIn [] lo hi := fun _ _ => rfl

private theorem supportedIn_polyBasis (i j : Fin 3) : SupportedIn (polyBasis i j) 0 0 := by
  unfold polyBasis
  split
  · exact supportedIn_pure 1
  · exact supportedIn_empty 0 0

private theorem supportedIn_polyBasis2 (i j : Pairing) : SupportedIn (polyBasis2 i j) 0 0 := by
  unfold polyBasis2
  split
  · exact supportedIn_pure 1
  · exact supportedIn_empty 0 0

private def lowerDegreeStep (s : Sign) (lo : Int) : Int :=
  if s = .negative then lo - 1 else lo

private def upperDegreeStep (s : Sign) (hi : Int) : Int :=
  if s = .positive then hi + 1 else hi

private theorem supportedIn_extendDegree {p : Polynomial} {lo hi : Int} (s : Sign)
    (h : SupportedIn p lo hi) : SupportedIn p (lowerDegreeStep s lo) (upperDegreeStep s hi) :=
  supportedIn_widen h (by cases s <;> simp [lowerDegreeStep] <;> omega)
    (by cases s <;> simp [upperDegreeStep] <;> omega)

private theorem supportedIn_stepShift {p q : Polynomial} {lo hi c : Int} (s : Sign)
    (hp : SupportedIn p (lowerDegreeStep s lo) (upperDegreeStep s hi))
    (hq : SupportedIn q lo hi) :
    SupportedIn (addShift p q s.exponent c) (lowerDegreeStep s lo) (upperDegreeStep s hi) := by
  apply supportedIn_addShift hp hq <;> cases s <;> simp [lowerDegreeStep, upperDegreeStep, Sign.exponent] <;> omega

private theorem supportedIn_polyCrossing (c : Crossing 3) (u : PolyColumn) (j : Fin 3)
    {lo hi : Int} (h : ∀ i, SupportedIn (u i) lo hi) :
    SupportedIn (polyCrossing c u j) (lowerDegreeStep c.sign lo) (upperDegreeStep c.sign hi) := by
  by_cases same : j = c.index
  · let left := if j.val = 0 then [] else if j.val = 1 then u 0 else u 1
    let right := if j.val = 2 then [] else if j.val = 1 then u 2 else u 1
    have hl : SupportedIn left lo hi := by
      unfold left
      split
      · exact supportedIn_empty lo hi
      · split <;> apply h
    have hr : SupportedIn right lo hi := by
      unfold right
      split
      · exact supportedIn_empty lo hi
      · split <;> apply h
    match s : c.sign with
    | .positive =>
      have step : SupportedIn (addShift (addShift right left 1 1) (u j) 1 (-1))
          (lowerDegreeStep .positive lo) (upperDegreeStep .positive hi) :=
        supportedIn_stepShift .positive
          (supportedIn_stepShift .positive (supportedIn_extendDegree .positive hr) hl) (h j)
      simpa only [polyCrossing, same, ↓reduceIte, s, left, right] using step
    | .negative =>
      have step : SupportedIn (addShift (addShift left right (-1) 1) (u j) (-1) (-1))
          (lowerDegreeStep .negative lo) (upperDegreeStep .negative hi) :=
        supportedIn_stepShift .negative
          (supportedIn_stepShift .negative (supportedIn_extendDegree .negative hl) hr) (h j)
      simpa only [polyCrossing, same, ↓reduceIte, s, left, right] using step
  · simpa only [polyCrossing, same, ↓reduceIte] using supportedIn_extendDegree c.sign (h j)

private theorem supportedIn_polyCrossingFolded (c : Crossing 2) (u : Column2 Polynomial) (j : Pairing)
    {lo hi : Int} (h : ∀ i, SupportedIn (u i) lo hi) :
    SupportedIn (polyCrossingFolded c u j) (lowerDegreeStep c.sign lo) (upperDegreeStep c.sign hi) := by
  obtain ⟨index, sign⟩ := c
  have empty (s : Sign) : SupportedIn [] (lowerDegreeStep s lo) (upperDegreeStep s hi) :=
    supportedIn_empty _ _
  have unshift (s : Sign) (i : Pairing) := supportedIn_extendDegree s (h i)
  by_cases hz : index.val = 0 <;> cases sign <;> cases j <;>
    simp only [polyCrossingFolded, hz, ↓reduceIte]
  · exact supportedIn_stepShift .positive (unshift .positive .nested) (h .parallel)
  · exact unshift .positive .nested
  · exact supportedIn_stepShift .negative
      (supportedIn_stepShift .negative (empty .negative) (h .nested)) (h .parallel)
  · exact unshift .negative .nested
  · exact unshift .positive .parallel
  · exact supportedIn_stepShift .positive
      (supportedIn_stepShift .positive (empty .positive) (h .parallel)) (h .nested)
  · exact unshift .negative .parallel
  · exact supportedIn_stepShift .negative (unshift .negative .parallel) (h .nested)

private theorem supportedIn_polyWord (w : BraidWord 3) (i j : Fin 3) :
    SupportedIn (polyWord w (polyBasis i) j) (-(negativeCrossingCount w : Int)) (positiveCrossingCount w) := by
  induction w generalizing j with
  | nil => exact supportedIn_polyBasis i j
  | cons c w ih =>
    have step := supportedIn_polyCrossing c (polyWord w (polyBasis i)) j ih
    rw [polyWord]
    cases h : c.sign <;>
      simpa [positiveCrossingCount, negativeCrossingCount, List.countP_cons, h,
        lowerDegreeStep, upperDegreeStep, Int.neg_add, Int.sub_eq_add_neg] using step

private theorem supportedIn_polyWordFolded (w : BraidWord 3) (i j : Pairing) :
    SupportedIn (polyWordFolded w (polyBasis2 i) j) (-(negativeCrossingCount w : Int))
      (positiveCrossingCount w) := by
  induction w generalizing j with
  | nil => exact supportedIn_polyBasis2 i j
  | cons c w ih =>
    have step := supportedIn_polyCrossingFolded (foldCrossing c) (polyWordFolded w (polyBasis2 i)) j ih
    have sign : (foldCrossing c).sign = c.sign := rfl
    rw [sign] at step
    rw [polyWordFolded]
    cases h : c.sign <;>
      simpa [positiveCrossingCount, negativeCrossingCount, List.countP_cons, h,
        lowerDegreeStep, upperDegreeStep, Int.neg_add, Int.sub_eq_add_neg] using step

theorem supportedIn_standardTracePolynomial (w : BraidWord 3) :
    SupportedIn (standardTracePolynomial w) (-(negativeCrossingCount w : Int))
      (positiveCrossingCount w) :=
  supportedIn_addShift (supportedIn_addShift (supportedIn_polyWord w 0 0)
    (supportedIn_polyWord w 1 1) (by omega) (by omega))
    (supportedIn_polyWord w 2 2) (by omega) (by omega)

theorem supportedIn_foldedTracePolynomial (w : BraidWord 3) :
    SupportedIn (foldedTracePolynomial w) (-(negativeCrossingCount w : Int))
      (positiveCrossingCount w) :=
  supportedIn_addShift (supportedIn_polyWordFolded w .parallel .parallel)
    (supportedIn_polyWordFolded w .nested .nested) (by omega) (by omega)

/-- One more sample than the word has crossings suffices to check that its
reduced four-strand Burau action fixes the basis. Positive crossings only
increase the upper support bound, and negative crossings only decrease
the lower bound. -/
theorem burauWord_fixedBasis_of_samples (w : BraidWord 3) (samples : List Rat)
    (distinct : samples.Nodup) (nonzero : ∀ t ∈ samples, t ≠ 0)
    (count : w.length+1 ≤ samples.length)
    (fixed : ∀ t ∈ samples, ∀ i : Fin 3,
      burauWord t t⁻¹ w (supported i 1) = supported i 1) :
    ∀ t : Rat, t ≠ 0 → ∀ i : Fin 3, burauWord t t⁻¹ w (supported i 1) = supported i 1 := by
  intro t ht i
  funext j
  have entry (a : Rat) (ha : a ≠ 0) :
      evaluate a (polyWord w (polyBasis i) j) = burauWord a a⁻¹ w (supported i 1) j := by
    have h := congrFun (evaluate_polyWord a ha w (polyBasis i)) j
    simpa only [evaluate_polyBasis] using h
  have evaluations (a : Rat) (ha : a ∈ samples) :
      evaluate a (polyWord w (polyBasis i) j) = evaluate a (polyBasis i j) := by
    rw [entry a (nonzero a ha), fixed a ha i, congrFun (evaluate_polyBasis a i) j]
  have supportSize :
      ((positiveCrossingCount w : Int) - (-(negativeCrossingCount w : Int)) + 1).toNat
        ≤ samples.length := by
    rw [length_eq_crossingCounts] at count
    omega
  have coeff := coefficient_eq_of_samples _ _ (-(negativeCrossingCount w : Int))
    (positiveCrossingCount w) samples distinct nonzero supportSize (supportedIn_polyWord w i j)
    (supportedIn_widen (supportedIn_polyBasis i j) (by omega) (by omega)) evaluations
  rw [← entry t ht, evaluate_congr t (congrFun coeff), congrFun (evaluate_polyBasis t i) j]

private def nextColumnEntry (u : PolyColumn) (j : Fin 3) : Polynomial :=
  if j.val = 2 then [] else if j.val = 1 then u 2 else u 1

private theorem coefficient_polyCrossing_lowest_positive (c : Crossing 3) (sign : c.sign = .positive)
    (u : PolyColumn) (j : Fin 3) {lo hi : Int} (h : ∀ i, SupportedIn (u i) lo hi) :
    coefficient (polyCrossing c u j) lo =
      if j = c.index then coefficient (nextColumnEntry u j) lo else coefficient (u j) lo := by
  by_cases same : j = c.index
  · subst j
    have below (i : Fin 3) := h i (lo-1) (Or.inl (by omega))
    have left : coefficient (if c.index.val = 0 then [] else if c.index.val = 1 then u 0 else u 1) (lo-1) = 0 := by
      split
      · rfl
      · split <;> apply below
    simp only [polyCrossing, ↓reduceIte, sign, coefficient_addShift, below, left, nextColumnEntry,
      Int.mul_zero, Int.add_zero]
  · simp [polyCrossing, same]

private theorem coefficient_polyCrossing_lowest_negative (c : Crossing 3) (sign : c.sign = .negative)
    (u : PolyColumn) (j : Fin 3) {lo hi : Int} (h : ∀ i, SupportedIn (u i) lo hi) :
    coefficient (polyCrossing c u j) (lo-1) =
      if j = c.index then coefficient (nextColumnEntry u j) lo - coefficient (u j) lo else 0 := by
  have below (i : Fin 3) := h i (lo-1) (Or.inl (by omega))
  by_cases same : j = c.index
  · subst j
    have left : coefficient (if c.index.val = 0 then [] else if c.index.val = 1 then u 0 else u 1) (lo-1) = 0 := by
      split
      · rfl
      · split <;> apply below
    simp only [polyCrossing, ↓reduceIte, sign, coefficient_addShift, left, nextColumnEntry,
      show lo-1-(-1) = lo by omega, Int.one_mul, Int.zero_add, Int.neg_one_mul]
    rw [Int.sub_eq_add_neg]
  · simp [polyCrossing, same, below]

private def lowestDiagonalSurvives (w : BraidWord 3) (i : Fin 3) : Bool :=
  w.all fun c => match c.sign with
    | .positive => !(c.index == i)
    | .negative => c.index == i

private theorem lowestDiagonalSurvives_iff (w : BraidWord 3) (i : Fin 3) :
    lowestDiagonalSurvives w i = true ↔ ∀ c ∈ w, c.sign = .negative ↔ c.index = i := by
  simp only [lowestDiagonalSurvives, List.all_eq_true]
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro _
  cases c.sign <;> simp

private theorem lowest_polyWord (w : BraidWord 3) (i : Fin 3) :
    let low j := coefficient (polyWord w (polyBasis i) j) (-(negativeCrossingCount w : Int))
    (∀ j, i < j → low j = 0) ∧
      low i = (if lowestDiagonalSurvives w i then (-1 : Int)^(negativeCrossingCount w) else 0) := by
  induction w with
  | nil =>
    simp only [polyWord]
    constructor
    · intro j hij
      have ne : j ≠ i := fun same => by subst j; omega
      simp [polyBasis, ne, coefficient]
    · simp [polyBasis, coefficient, negativeCrossingCount, lowestDiagonalSurvives]
  | cons c w ih =>
    let u := polyWord w (polyBasis i)
    let e := -(negativeCrossingCount w : Int)
    have hnext (j : Fin 3) (hij : i ≤ j) : coefficient (nextColumnEntry u j) e = 0 := by
      rcases fin_three j with rfl | rfl | rfl
      · change coefficient (u 1) e = 0
        exact ih.1 1 (by omega)
      · change coefficient (u 2) e = 0
        exact ih.1 2 (by omega)
      · rfl
    have high (j : Fin 3) (lt : i < j) : coefficient (u j) e = 0 := ih.1 j lt
    have diag : coefficient (u i) e =
        (if lowestDiagonalSurvives w i then (-1 : Int)^(negativeCrossingCount w) else 0) := ih.2
    have supp (j : Fin 3) : SupportedIn (u j) e (positiveCrossingCount w) :=
      supportedIn_polyWord w i j
    cases sign : c.sign
    · have count : negativeCrossingCount (c :: w) = negativeCrossingCount w := by
        simp [negativeCrossingCount, sign]
      have step (j : Fin 3) (hij : i ≤ j) :
          coefficient (polyWord (c :: w) (polyBasis i) j) e =
            if j = c.index then 0 else coefficient (u j) e := by
        rw [polyWord, coefficient_polyCrossing_lowest_positive c sign _ _ supp, hnext j hij]
      simp only [count]
      constructor
      · intro j hij
        rw [step j (by omega), high j hij]
        simp
      · rw [step i (by omega), diag]
        by_cases same : i = c.index
        · simp [lowestDiagonalSurvives, same, sign]
        · have other : c.index ≠ i := Ne.symm same
          simp [lowestDiagonalSurvives, same, other, sign]
    · have count : negativeCrossingCount (c :: w) = negativeCrossingCount w + 1 := by
        simp [negativeCrossingCount, sign]
      have degree : -(negativeCrossingCount (c :: w) : Int) = e-1 := by
        rw [count]
        dsimp [e]
        omega
      have step (j : Fin 3) (hij : i ≤ j) :
          coefficient (polyWord (c :: w) (polyBasis i) j) (e-1) =
            if j = c.index then -coefficient (u j) e else 0 := by
        rw [polyWord, coefficient_polyCrossing_lowest_negative c sign _ _ supp, hnext j hij]
        simp
      dsimp only
      rw [degree, count]
      constructor
      · intro j hij
        rw [step j (by omega), high j hij]
        simp
      · rw [step i (by omega), diag]
        by_cases same : i = c.index
        · simp [lowestDiagonalSurvives, same, sign, Int.pow_succ]
          split <;> simp
        · have other : c.index ≠ i := Ne.symm same
          simp [lowestDiagonalSurvives, same, other, sign]

private theorem coefficient_standardTracePolynomial_lowest_nonpositive (w : BraidWord 3)
    (odd : negativeCrossingCount w % 2 = 1) :
    coefficient (standardTracePolynomial w) (-(negativeCrossingCount w : Int)) ≤ 0 := by
  have alt : (-1 : Int) ^ (negativeCrossingCount w) = -1 := by
    have square (k : Nat) : (-1 : Int)^(2*k) = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, Int.pow_add, ih]; decide
    rw [show negativeCrossingCount w = 2*(negativeCrossingCount w/2)+1 by omega,
      Int.pow_succ, square]
    decide
  have diagonal (i : Fin 3) :
      coefficient (polyWord w (polyBasis i) i) (-(negativeCrossingCount w : Int)) ≤ 0 := by
    have diag := (lowest_polyWord w i).2
    dsimp only at diag
    rw [diag, alt]
    split <;> omega
  have h0 := diagonal 0
  have h1 := diagonal 1
  have h2 := diagonal 2
  simp only [standardTracePolynomial, coefficient_addShift, Int.sub_zero, Int.one_mul]
  omega

private theorem coefficient_standardTracePolynomial_lowest_ne_zero_iff (w : BraidWord 3) :
    coefficient (standardTracePolynomial w) (-(negativeCrossingCount w : Int)) ≠ 0 ↔
      ∃ i : Fin 3, lowestDiagonalSurvives w i = true := by
  have diag (i : Fin 3) := (lowest_polyWord w i).2
  dsimp only at diag
  have exists_iff :
      (∃ i : Fin 3, lowestDiagonalSurvives w i = true) ↔
        lowestDiagonalSurvives w 0 = true ∨ lowestDiagonalSurvives w 1 = true ∨
          lowestDiagonalSurvives w 2 = true := by
    constructor
    · rintro ⟨i, h⟩
      rcases fin_three i with rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (zero | one | two)
      · exact ⟨0, zero⟩
      · exact ⟨1, one⟩
      · exact ⟨2, two⟩
  have power : (-1 : Int)^(negativeCrossingCount w) ≠ 0 := Int.pow_ne_zero (by decide)
  rw [exists_iff]
  simp only [standardTracePolynomial, coefficient_addShift, Int.sub_zero, Int.one_mul, diag]
  cases lowestDiagonalSurvives w 0 <;> cases lowestDiagonalSurvives w 1 <;>
    cases lowestDiagonalSurvives w 2 <;> simp <;> omega

theorem evaluate_loopWeightedTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    evaluate t (loopWeightedTracePolynomial w) =
      let d := t + t⁻¹ + 2
      d ^ 2 - 3*d + 1 + (d - 1) * standardBurauTrace t t⁻¹ w + foldedBurauTrace t t⁻¹ w := by
  have h : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have ha : t ^ (-2 : Int) = t⁻¹ * t⁻¹ := by
    rw [show (-2 : Int) = -1 + -1 by decide, Rat.zpow_add ht, Lean.Grind.Field.zpow_neg_one]
  have hb : t ^ (2 : Int) = t*t := by
    rw [show (2 : Int) = 1 + 1 by decide, Rat.zpow_add ht, Rat.zpow_one]
  simp only [loopWeightedTracePolynomial, evaluate_addShift _ ht, evaluate_foldedTracePolynomial t ht,
    evaluate_standardTracePolynomial t ht, Rat.intCast_one, Rat.one_mul, Rat.zpow_zero,
    Rat.zpow_one, Lean.Grind.Field.zpow_neg_one]
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, ha, hb, Lean.Grind.Field.zpow_neg_one, Rat.zpow_zero, Rat.zpow_one]
  grind

private theorem power_nonzero (a : Rat) (ha : a ≠ 0) (m : Int) : a^m ≠ 0 := by
  intro z
  have prod : a^m * a^(-m) = 1 := by rw [← Rat.zpow_add ha, Int.add_right_neg, Rat.zpow_zero]
  rw [z, Rat.zero_mul] at prod
  exact (by decide : (0 : Rat) ≠ 1) prod

private theorem zpow_comp (a : Rat) (ha : a ≠ 0) (m k : Int) :
    (a ^ m) ^ k = a ^ (m*k) := by
  have hn : ∀ n : Nat, (a ^ m) ^ (n : Int) = a ^ (m*n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Rat.zpow_add_one (power_nonzero a ha m), ih,
        Int.mul_add, Int.mul_one, Rat.zpow_add ha]
  cases k with
  | ofNat n => exact hn n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : Nat) : Int) by omega, Rat.zpow_neg, hn,
      Int.mul_neg, Rat.zpow_neg]

private def rescale (m : Int) (p : Polynomial) : Polynomial :=
  p.map fun (e, c) => (m*e,c)

private theorem evaluate_rescale (a : Rat) (ha : a ≠ 0) (m : Int) (p : Polynomial) :
    evaluate a (rescale m p) = evaluate (a ^ m) p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change (c : Rat) * a ^ (m*e) + evaluate a (rescale m p) =
      (c : Rat) * (a ^ m) ^ e + evaluate (a ^ m) p
    rw [zpow_comp a ha, ih]

private theorem coefficient_rescale (p : Polynomial) (m : Int) (hm : m ≠ 0) (e : Int) :
    coefficient (rescale m p) (m*e) = coefficient p e := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨f,c⟩ := term
    have eq : m*e = m*f ↔ e = f := ⟨Int.eq_of_mul_eq_mul_left hm, fun h => h ▸ rfl⟩
    change (if m*e = m*f then c else 0) + coefficient (rescale m p) (m*e) =
      (if e = f then c else 0) + coefficient p e
    simp only [eq, ih]

private theorem writhe_parity_length (w : BraidWord 3) : writhe w % 2 = (w.length : Int) % 2 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have h : writhe (c :: w) = c.sign.exponent + writhe w := rfl
    rw [h, List.length_cons, Int.natCast_succ]
    cases c.sign <;> simp only [Sign.exponent] <;> omega

private theorem unit_trace_at_bracketParameter (a : Rat) (ha : a ≠ 0) (w : BraidWord 3) (k : Int)
    (hw : writhe w = 2*k-1) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    evaluate (a ^ (-4 : Int)) (loopWeightedTracePolynomial w) =
      evaluate (a ^ (-4 : Int)) [(-k, 1), (1-k, 1)] := by
  have ht : a ^ (-4 : Int) ≠ 0 := power_nonzero a ha _
  have inv : (a ^ (-4 : Int))⁻¹ = a ^ (4 : Int) := by
    rw [← Rat.zpow_neg]
    rfl
  have sign : parity w = -1 := by
    unfold parity
    omega
  have hsq : loopValue a ^ 2 = a ^ (-4 : Int) + a ^ (4 : Int) + 2 := by
    unfold loopValue
    have x : a ^ (2 : Int) * a ^ (-2 : Int) = 1 := by
      rw [← Rat.zpow_add ha, show (2 : Int) + -2 = 0 by decide, Rat.zpow_zero]
    have p : a ^ (2 : Int) * a ^ (2 : Int) = a ^ (4 : Int) := by rw [← Rat.zpow_add ha]; rfl
    have q : a ^ (-2 : Int) * a ^ (-2 : Int) = a ^ (-4 : Int) := by rw [← Rat.zpow_add ha]; rfl
    grind
  have h := unitJones_trace_constraint a ha w unit
  let sum := loopValue a ^ 4 - 3 * loopValue a ^ 2 + 1 +
    (loopValue a ^ 2 - 1) * standardBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w +
      foldedBurauTrace (a ^ (-4 : Int)) (a ^ (4 : Int)) w
  have he : loopValue a = (-1 : Rat) * a ^ (-2 * writhe w) * sum := by
    rw [sign] at h
    exact h
  have hi : a ^ (-2 * writhe w) * a ^ (2 * writhe w) = 1 := by
    rw [← Rat.zpow_add ha, show -2 * writhe w + 2 * writhe w = 0 by omega, Rat.zpow_zero]
  have htrace : sum = loopValue a * (-1) * a ^ (2 * writhe w) := by
    rw [he]
    grind
  have htarget : evaluate (a ^ (-4 : Int)) (loopWeightedTracePolynomial w) = sum := by
    rw [evaluate_loopWeightedTracePolynomial _ ht, inv]
    dsimp [sum]
    rw [show loopValue a ^ 4 = (loopValue a ^ 2) ^ 2 by
      simp only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; grind, hsq]
  rw [htarget, htrace]
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, Rat.add_zero, zpow_comp a ha, loopValue]
  have h1 := Rat.zpow_add ha 2 (2 * writhe w)
  have h2 := Rat.zpow_add ha (-2) (2 * writhe w)
  rw [show 2 + 2 * writhe w = -4 * (-k) by omega] at h1
  rw [show -2 + 2 * writhe w = -4 * (1-k) by omega] at h2
  grind

/-- The nondegenerate Laurent identity before taking the first coefficient. -/
theorem unitJones_loopWeightedTracePolynomial (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let k := (writhe w + 1) / 2
    coefficient (loopWeightedTracePolynomial w) = coefficient [(-k, 1), (1-k, 1)] := by
  let k := (writhe w + 1) / 2
  have len := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at len
  have hw : writhe w = 2*k-1 := by
    have p := writhe_parity_length w
    dsimp [k]
    omega
  let p := loopWeightedTracePolynomial w
  let q : Polynomial := [(-k, 1), (1-k, 1)]
  have heq : coefficient (rescale (-4) p) = coefficient (rescale (-4) q) := by
    apply coefficient_eq_of_evaluations
    intro a ha
    rw [evaluate_rescale a ha, evaluate_rescale a ha]
    exact unit_trace_at_bracketParameter a ha w k hw unit
  funext e
  have h := congrFun heq (-4*e)
  rw [coefficient_rescale _ _ (by decide), coefficient_rescale _ _ (by decide)] at h
  exact h

private theorem coefficient_loopWeightedTracePolynomial (w : BraidWord 3) (e : Int) :
    coefficient (loopWeightedTracePolynomial w) e =
      coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e +
        coefficient (standardTracePolynomial w) (e+1) +
        coefficient (standardTracePolynomial w) e +
        coefficient (standardTracePolynomial w) (e-1) +
        coefficient (foldedTracePolynomial w) e := by
  simp [loopWeightedTracePolynomial, coefficient_addShift, Int.sub_eq_add_neg]

private theorem loopScalar_coefficient_below (e : Int) (below : e < -2) :
    coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e = 0 := by
  simp [coefficient, show e ≠ -2 by omega, show e ≠ -1 by omega, show e ≠ 0 by omega,
    show e ≠ 1 by omega, show e ≠ 2 by omega]

private theorem loopWeightedTracePolynomial_coefficient_below (w : BraidWord 3) (e : Int)
    (scalar : e < -2) (trace : e < -(negativeCrossingCount w : Int)-1) :
    coefficient (loopWeightedTracePolynomial w) e = 0 := by
  rw [coefficient_loopWeightedTracePolynomial, loopScalar_coefficient_below _ scalar]
  have hs := supportedIn_standardTracePolynomial w
  have hf := supportedIn_foldedTracePolynomial w
  rw [hs (e+1) (Or.inl (by omega)), hs e (Or.inl (by omega)),
    hs (e-1) (Or.inl (by omega)), hf e (Or.inl (by omega))]
  rfl

private theorem unitJones_loopWeightedTracePolynomial_lowest (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    coefficient (loopWeightedTracePolynomial w) (-((writhe w+1)/2)) = 1 := by
  let k := (writhe w+1)/2
  have polys : coefficient (loopWeightedTracePolynomial w) = coefficient [(-k,1),(1-k,1)] :=
    unitJones_loopWeightedTracePolynomial w knot unit
  change coefficient (loopWeightedTracePolynomial w) (-k) = 1
  rw [congrFun polys (-k)]
  simp [coefficient, show -k ≠ 1-k by omega]

/-- At fixed negative crossing count, the unit Jones condition bounds the
number of positive crossings, without a crossing-count search. -/
theorem unitJones_positiveCrossingCount_bound (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    positiveCrossingCount w ≤ max (3*negativeCrossingCount w+1) (negativeCrossingCount w+3) := by
  have hw := writhe_eq_crossingCounts w
  have hc := unitJones_loopWeightedTracePolynomial_lowest w knot unit
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  have odd : writhe w % 2 = 1 := by
    rw [writhe_parity_length]
    omega
  have h : -((writhe w+1)/2) ≥ -2 ∨ -((writhe w+1)/2) ≥ -(negativeCrossingCount w : Int)-1 := by
    by_cases first : -((writhe w+1)/2) ≥ -2
    · exact Or.inl first
    · right
      by_cases second : -((writhe w+1)/2) ≥ -(negativeCrossingCount w : Int)-1
      · exact second
      · have zero := loopWeightedTracePolynomial_coefficient_below w (-((writhe w+1)/2))
          (by omega) (by omega)
        omega
  by_cases n : negativeCrossingCount w = 0
  · simp [n]
    omega
  · rw [Nat.max_eq_left (by omega)]
    omega

private theorem coefficient_loopWeightedTracePolynomial_at_lowerBound
    (w : BraidWord 3) (many : 2 ≤ negativeCrossingCount w) :
    coefficient (loopWeightedTracePolynomial w) (-(negativeCrossingCount w : Int)-1) =
      coefficient (standardTracePolynomial w) (-(negativeCrossingCount w : Int)) := by
  rw [coefficient_loopWeightedTracePolynomial, loopScalar_coefficient_below _ (by omega)]
  have hs := supportedIn_standardTracePolynomial w
  have hf := supportedIn_foldedTracePolynomial w
  rw [hs (_-1) (Or.inl (by omega)), hs (_-1-1) (Or.inl (by omega)),
    hf (_-1) (Or.inl (by omega)),
    show -(negativeCrossingCount w : Int)-1+1 = -(negativeCrossingCount w : Int) by omega]
  simp

/-- A unit-Jones knot word with at least two negative crossings attains the
positive-crossing bound precisely when its negative crossings occupy one
generator and every occurrence of that generator is negative. At equality the
negative crossing count is even. -/
theorem unitJones_saturatedCrossingCount_iff (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (many : 2 ≤ negativeCrossingCount w) :
    positiveCrossingCount w = 3*negativeCrossingCount w+1 ↔
      negativeCrossingCount w % 2 = 0 ∧
        ∃ i : Fin 3, ∀ c ∈ w, c.sign = .negative ↔ c.index = i := by
  let k := (writhe w+1)/2
  let low := -(negativeCrossingCount w : Int)-1
  have lowEq : coefficient (loopWeightedTracePolynomial w) low =
      coefficient (standardTracePolynomial w) (-(negativeCrossingCount w : Int)) :=
    coefficient_loopWeightedTracePolynomial_at_lowerBound w many
  have hw := writhe_eq_crossingCounts w
  constructor
  · intro equality
    have e : -k = low := by dsimp [k,low]; omega
    have first := unitJones_loopWeightedTracePolynomial_lowest w knot unit
    change coefficient (loopWeightedTracePolynomial w) (-k) = 1 at first
    rw [e, lowEq] at first
    have even : negativeCrossingCount w % 2 = 0 := by
      by_cases odd : negativeCrossingCount w % 2 = 1
      · have sign := coefficient_standardTracePolynomial_lowest_nonpositive w odd
        omega
      · omega
    have nonzero : coefficient (standardTracePolynomial w) (-(negativeCrossingCount w : Int)) ≠ 0 := by
      omega
    obtain ⟨i, hi⟩ := (coefficient_standardTracePolynomial_lowest_ne_zero_iff w).mp nonzero
    exact ⟨even, i, (lowestDiagonalSurvives_iff w i).mp hi⟩
  · rintro ⟨_, i, sign⟩
    have nonzero := (coefficient_standardTracePolynomial_lowest_ne_zero_iff w).mpr
      ⟨i, (lowestDiagonalSurvives_iff w i).mpr sign⟩
    have p : coefficient (loopWeightedTracePolynomial w) = coefficient [(-k,1),(1-k,1)] :=
      unitJones_loopWeightedTracePolynomial w knot unit
    rw [← lowEq, congrFun p low] at nonzero
    have onSupport : low = -k ∨ low = 1-k := by
      by_cases left : low = -k
      · exact Or.inl left
      · right
        by_cases right : low = 1-k
        · exact right
        · exact False.elim (nonzero (by simp [coefficient, left, right]))
    have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
    change w.length % 2 = 3 % 2 at parity
    have odd : writhe w % 2 = 1 := by rw [writhe_parity_length]; omega
    have bound := unitJones_positiveCrossingCount_bound w knot unit
    rw [Nat.max_eq_left (by omega)] at bound
    dsimp [k,low] at onSupport
    omega

/-- An odd negative crossing count of at least three cannot attain the
extreme positive crossing count from Laurent support alone. -/
theorem unitJones_positiveCrossingCount_bound_of_odd (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (many : 3 ≤ negativeCrossingCount w) (odd : negativeCrossingCount w % 2 = 1) :
    positiveCrossingCount w + 1 ≤ 3*negativeCrossingCount w := by
  have bound := unitJones_positiveCrossingCount_bound w knot unit
  rw [Nat.max_eq_left (by omega)] at bound
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  rw [length_eq_crossingCounts] at parity
  by_cases enough : positiveCrossingCount w + 1 ≤ 3*negativeCrossingCount w
  · exact enough
  exfalso
  have count : positiveCrossingCount w = 3*negativeCrossingCount w + 1 := by omega
  have hw := writhe_eq_crossingCounts w
  have degree : -((writhe w+1)/2) = -(negativeCrossingCount w : Int)-1 := by omega
  have hc := unitJones_loopWeightedTracePolynomial_lowest w knot unit
  rw [degree, coefficient_loopWeightedTracePolynomial_at_lowerBound w (by omega)] at hc
  have low := coefficient_standardTracePolynomial_lowest_nonpositive w odd
  omega

/-- A unit-Jones four-strand knot word with at most three negative crossings
has length at most eleven. -/
theorem unitJones_length_le_eleven_of_negativeCrossingCount_le_three
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) (negative : negativeCrossingCount w ≤ 3) :
    w.length ≤ 11 := by
  rw [length_eq_crossingCounts]
  by_cases three : negativeCrossingCount w = 3
  · have h := unitJones_positiveCrossingCount_bound_of_odd w knot unit (by omega) (by omega)
    omega
  · have h := unitJones_positiveCrossingCount_bound w knot unit
    omega

private def derivative (p : Polynomial) : Polynomial := p.map fun (e,c) => (e-1,e*c)

private theorem coefficient_derivative (p : Polynomial) (e : Int) :
    coefficient (derivative p) e = (e+1)*coefficient p (e+1) := by
  induction p with
  | nil => simp [derivative, coefficient]
  | cons term p ih =>
    obtain ⟨f,c⟩ := term
    change (if e = f-1 then f*c else 0) + coefficient (derivative p) e =
      (e+1)*((if e+1 = f then c else 0) + coefficient p (e+1))
    by_cases h : e+1 = f
    · have h' : e = f-1 := by omega
      rw [ite_eq_left h', ite_eq_left h, ih, h, Int.mul_add]
    · have h' : e ≠ f-1 := by omega
      simp [h', h, ih]

private theorem coefficient_derivative_addShift (p q : Polynomial) (d c : Int) :
    coefficient (derivative (addShift p q d c)) =
      coefficient (addShift (addShift (derivative p) (derivative q) d c) q (d-1) (c*d)) := by
  funext e
  simp only [coefficient_addShift, coefficient_derivative]
  rw [show e - d + 1 = e + 1 - d by omega, show e - (d-1) = e + 1 - d by omega]
  grind

private theorem evaluate_derivative_addShift (t : Rat) (ht : t ≠ 0)
    (p q : Polynomial) (d c : Int) :
    evaluate t (derivative (addShift p q d c)) =
      evaluate t (derivative p) + (c : Rat)*t^d*evaluate t (derivative q) +
        ((c*d : Int) : Rat)*t^(d-1)*evaluate t q := by
  rw [evaluate_congr t (congrFun (coefficient_derivative_addShift p q d c))]
  simp only [evaluate_addShift _ ht]

private theorem derivative_congr {p q : Polynomial} (same : coefficient p = coefficient q) :
    coefficient (derivative p) = coefficient (derivative q) := by
  funext e
  rw [coefficient_derivative, coefficient_derivative, congrFun same (e+1)]

private theorem evaluate_secondDerivative_addShift (t : Rat) (ht : t ≠ 0)
    (p q : Polynomial) (d c : Int) :
    evaluate t (derivative (derivative (addShift p q d c))) =
      evaluate t (derivative (derivative p)) + (c : Rat)*t^d*evaluate t (derivative (derivative q)) +
        ((2*c*d : Int) : Rat)*t^(d-1)*evaluate t (derivative q) +
          ((c*d*(d-1) : Int) : Rat)*t^(d-2)*evaluate t q := by
  have same := derivative_congr (coefficient_derivative_addShift p q d c)
  rw [evaluate_congr t (congrFun same)]
  simp only [evaluate_derivative_addShift _ ht, Rat.intCast_mul, show ((2 : Int) : Rat) = 2 from rfl]
  rw [show d-1-1 = d-2 by omega]
  grind

/-- The formal derivative of a Laurent polynomial at minus one. -/
def derivativeAtMinusOne (p : Polynomial) : Rat := evaluate (-1) (derivative p)

/-- The first derivative of a shifted Laurent sum at minus one. -/
theorem derivativeAtMinusOne_addShift (p q : Polynomial) (d c : Int) :
    derivativeAtMinusOne (addShift p q d c) =
      derivativeAtMinusOne p + (c : Rat)*(-1 : Rat)^d*derivativeAtMinusOne q +
        ((c*d : Int) : Rat)*(-1 : Rat)^(d-1)*evaluate (-1) q :=
  evaluate_derivative_addShift _ (by decide) p q d c

private theorem coefficient_evenShift (p q : Polynomial) (n : Nat)
    (shift : ∀ t : Rat, t ≠ 0 → evaluate t p = t ^ (2*n) * evaluate t q) :
    coefficient p = coefficient (addShift [] q (2*(n : Int)) 1) := by
  apply coefficient_eq_of_evaluations
  intro t ht
  rw [shift t ht, evaluate_addShift _ ht]
  change t^(2*n) * evaluate t q = (0 : Rat) + (1*t^(2*(n : Int)))*evaluate t q
  rw [show 2*(n : Int) = ((2*n : Nat) : Int) by simp [Int.natCast_mul], Rat.zpow_natCast]
  simp [Rat.zero_add]

theorem minusOne_evenExponent (n : Int) : (-1 : Rat)^(2*n) = 1 := by
  rw [← zpow_comp (-1) (by decide), show (-1 : Rat)^(2 : Int) = 1 by decide +kernel]
  cases n with
  | ofNat m => simp [Rat.zpow_natCast, Lean.Grind.Semiring.one_pow]
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1 : Nat) : Int) by omega, Rat.zpow_neg,
      Rat.zpow_natCast, Lean.Grind.Semiring.one_pow]
    decide +kernel

theorem derivativeAtMinusOne_evenShift (p q : Polynomial) (n : Nat)
    (shift : ∀ t : Rat, t ≠ 0 → evaluate t p = t ^ (2*n) * evaluate t q) :
    derivativeAtMinusOne p = derivativeAtMinusOne q - (2*(n : Rat))*evaluate (-1) q := by
  unfold derivativeAtMinusOne
  rw [evaluate_congr (-1) (congrFun (derivative_congr (coefficient_evenShift p q n shift))),
    evaluate_derivative_addShift _ (by decide), minusOne_evenExponent]
  have hn : (-1 : Rat)^(2*(n : Int)-1) = -1 := by
    rw [show 2*(n : Int)-1 = 2*(n : Int)+(-1) by omega, Rat.zpow_add (by decide),
      minusOne_evenExponent]
    decide +kernel
  rw [hn]
  simp [derivative, evaluate, Rat.intCast_natCast, Rat.mul_neg]
  grind

/-- The second formal derivative of a Laurent polynomial at minus one. -/
def secondDerivativeAtMinusOne (p : Polynomial) : Rat := evaluate (-1) (derivative (derivative p))

theorem secondDerivativeAtMinusOne_evenShift (p q : Polynomial) (n : Nat)
    (shift : ∀ t : Rat, t ≠ 0 → evaluate t p = t ^ (2*n) * evaluate t q) :
    secondDerivativeAtMinusOne p = secondDerivativeAtMinusOne q -
      4*(n : Rat)*derivativeAtMinusOne q + (2*(n : Rat))*(2*(n : Rat)-1)*evaluate (-1) q := by
  unfold secondDerivativeAtMinusOne derivativeAtMinusOne
  rw [evaluate_congr (-1) (congrFun (derivative_congr (derivative_congr (coefficient_evenShift p q n shift)))),
    evaluate_secondDerivative_addShift _ (by decide), minusOne_evenExponent]
  have h (b : Int) : (-1 : Rat)^(2*(n : Int)-b) = (-1 : Rat)^(-b) := by
    rw [show 2*(n : Int)-b = 2*(n : Int)+(-b) by omega, Rat.zpow_add (by decide),
      minusOne_evenExponent, Rat.one_mul]
  rw [h, h, show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel,
    show (-1 : Rat)^(-2 : Int) = 1 by decide +kernel]
  simp [derivative, evaluate, Rat.intCast_natCast, Rat.mul_neg, Rat.intCast_sub]
  grind

/-- First derivative of each Burau trace in its Laurent parameter, at −1. -/
def burauTraceDerivativesAtMinusOne (w : BraidWord 3) : Rat × Rat :=
  (derivativeAtMinusOne (standardTracePolynomial w),
    derivativeAtMinusOne (foldedTracePolynomial w))

private def quotientColumn (u : Column3 Rat) : Column2 Rat
  | .parallel => u 0 - u 2
  | .nested => u 1

private theorem quotient_generator (c : Crossing 3) (u : Column3 Rat) :
    quotientColumn (burauGenerator (-1) (-1) c u) =
      burauGenerator2 (-1) (-1) (foldCrossing c) (quotientColumn u) := by
  obtain ⟨i,s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> cases s <;> cases j <;>
    simp [burauGenerator,burauGenerator2,foldCrossing,quotientColumn] <;> grind

private theorem quotient_word (w : BraidWord 3) (u : Column3 Rat) :
    quotientColumn (burauWord (-1) (-1) w u) = foldedBurauWord (-1) (-1) w (quotientColumn u) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [burauWord,foldedBurauWord,quotient_generator,ih]

private def fixedColumn (u : Column3 Rat) (i : Fin 3) : Rat :=
  (if i = 1 then 0 else 1) - u i

private theorem fixed_generator (c : Crossing 3) (u : Column3 Rat) :
    burauGenerator (-1) (-1) c (fixedColumn u) = fixedColumn (burauGenerator (-1) (-1) c u) := by
  obtain ⟨i,s⟩ := c
  funext j
  rcases fin_three i with rfl | rfl | rfl <;> cases s <;>
    rcases fin_three j with rfl | rfl | rfl <;> simp [burauGenerator,fixedColumn] <;> grind

private theorem fixed_word (w : BraidWord 3) (u : Column3 Rat) :
    burauWord (-1) (-1) w (fixedColumn u) = fixedColumn (burauWord (-1) (-1) w u) := by
  induction w with
  | nil => rfl
  | cons c w ih => simp only [burauWord, ih, fixed_generator]

/-- Every four-strand word satisfies the specialized trace relation at
Burau parameter minus one, without a Jones hypothesis. -/
theorem standardBurauTrace_minusOne (w : BraidWord 3) :
    standardBurauTrace (-1 : Rat) (-1) w = 1 + foldedBurauTrace (-1 : Rat) (-1) w := by
  have first : quotientColumn (supported 0 (1 : Rat)) = supported .parallel 1 := by
    funext j
    cases j <;> decide +kernel
  have second : quotientColumn (supported 1 (1 : Rat)) = supported .nested 1 := by
    funext j
    cases j <;> decide +kernel
  have third : fixedColumn (supported 0 (1 : Rat)) = supported 2 1 := by
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> decide +kernel
  have h0 := congrFun (quotient_word w (supported 0 1)) .parallel
  have h1 := congrFun (quotient_word w (supported 1 1)) .nested
  have h2 := congrFun (fixed_word w (supported 0 1)) 2
  rw [first] at h0
  rw [second] at h1
  rw [third] at h2
  simp only [quotientColumn] at h0 h1
  change burauWord (-1) (-1) w (supported 2 1) 2 =
    1 - burauWord (-1) (-1) w (supported 0 1) 2 at h2
  unfold standardBurauTrace foldedBurauTrace
  grind

private theorem negative_zpow (t : Rat) (w : Int) :
    (-t)^w = (-1 : Rat)^w * t^w := by
  have pow (n : Nat) : (-t)^n = (-1 : Rat)^n * t^n := by
    rw [show -t = (-1)*t by grind, Lean.Grind.CommSemiring.mul_pow]
  cases w with
  | ofNat n => exact pow n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : Nat) : Int) by omega]
    simp only [Rat.zpow_neg, Rat.zpow_natCast]
    rw [pow (n+1), Rat.inv_mul_rev, Rat.mul_comm]

private theorem parity_eq_minusOnePow (w : BraidWord 3) : (parity w : Rat) = (-1 : Rat)^writhe w := by
  have ht : (-1 : Rat) ≠ 0 := by decide
  unfold parity
  split
  · rename_i even
    rw [show writhe w = 2*(writhe w/2) by omega, minusOne_evenExponent]
    rfl
  · rename_i odd
    rw [show writhe w = 2*(writhe w/2)+1 by omega, Rat.zpow_add ht,
      minusOne_evenExponent, Rat.zpow_one]
    decide +kernel

private theorem foldedTracePolynomial_reciprocal (w : BraidWord 3) :
    coefficient (foldedTracePolynomial w) =
      coefficient (addShift [] (rescale (-1) (foldedTracePolynomial w)) (writhe w) (parity w)) := by
  apply coefficient_eq_of_evaluations
  intro t ht
  have inv : t ^ (-1 : Int) = t⁻¹ := Lean.Grind.Field.zpow_neg_one t
  have hi : t⁻¹ ≠ 0 := by rw [← inv]; exact power_nonzero t ht _
  rw [evaluate_foldedTracePolynomial _ ht, evaluate_addShift _ ht, evaluate_rescale _ ht, inv,
    evaluate_foldedTracePolynomial _ hi, Rat.inv_inv, foldedBurauTrace_reciprocal _ ht,
    negative_zpow, parity_eq_minusOnePow, show evaluate t [] = 0 from rfl, Rat.zero_add]

/-- At odd writhe the folded trace coefficients are antisymmetric under
reflection about half the writhe. -/
theorem foldedTracePolynomial_coefficient_at_reflection (w : BraidWord 3) (e : Int)
    (odd : writhe w % 2 = 1) :
    coefficient (foldedTracePolynomial w) (writhe w-e) = -coefficient (foldedTracePolynomial w) e := by
  have eq := congrFun (foldedTracePolynomial_reciprocal w) (writhe w-e)
  rw [coefficient_addShift, show writhe w-e-writhe w = (-1)*e by omega,
      coefficient_rescale _ _ (by decide)] at eq
  simpa [coefficient, parity, odd, Int.neg_mul, Int.one_mul] using eq

private theorem derivativeAtMinusOne_rescale_neg (p : Polynomial) :
    derivativeAtMinusOne (rescale (-1) p) = -derivativeAtMinusOne p := by
  have ht : (-1 : Rat) ≠ 0 := by decide
  induction p with
  | nil => decide +kernel
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    have same : (-1 : Rat)^(-e-1) = (-1 : Rat)^(e-1) := by
      rw [show -e-1 = (e-1)+2*(-e) by omega, Rat.zpow_add ht, minusOne_evenExponent, Rat.mul_one]
    change ((((-1 : Int)*e)*c : Int) : Rat)*(-1 : Rat)^((-1 : Int)*e-1) +
        derivativeAtMinusOne (rescale (-1) p) =
      -(((e*c : Int) : Rat)*(-1 : Rat)^(e-1) + derivativeAtMinusOne p)
    rw [show (-1 : Int)*e=-e by omega, same, Int.neg_mul, Rat.intCast_neg, ih]
    grind

/-- At minus one, the folded trace derivative is determined by the folded
trace and the writhe. -/
theorem foldedTraceDerivativeAtMinusOne_eq (w : BraidWord 3) :
    2*(burauTraceDerivativesAtMinusOne w).2 =
      -(writhe w : Rat)*foldedBurauTrace (-1 : Rat) (-1) w := by
  let p := foldedTracePolynomial w
  let s : Rat := parity w
  have ht : (-1 : Rat) ≠ 0 := by decide
  have sq : s*s = 1 := by dsimp [s,parity]; split <;> decide +kernel
  have pwr : (-1 : Rat)^(writhe w-1) = -s := by
    rw [show writhe w-1 = writhe w+(-1) by omega, Rat.zpow_add ht,
      ← parity_eq_minusOnePow, show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel]
    grind
  have value : evaluate (-1) (rescale (-1) p) = foldedBurauTrace (-1 : Rat) (-1) w := by
    rw [evaluate_rescale _ ht, show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel]
    exact (evaluate_foldedTracePolynomial _ ht w).trans (by rw [show (-1 : Rat)⁻¹ = -1 by decide +kernel])
  have hd := evaluate_congr (-1) (congrFun (derivative_congr (foldedTracePolynomial_reciprocal w)))
  change derivativeAtMinusOne p = evaluate (-1)
    (derivative (addShift [] (rescale (-1) p) (writhe w) (parity w))) at hd
  rw [evaluate_derivative_addShift _ ht, show evaluate (-1) (derivative []) = 0 from rfl,
    pwr, ← parity_eq_minusOnePow, Rat.intCast_mul, value] at hd
  change _ = 0+s*s*derivativeAtMinusOne (rescale (-1) p) +
    (s*(writhe w : Rat))*(-s)*foldedBurauTrace (-1 : Rat) (-1) w at hd
  rw [derivativeAtMinusOne_rescale_neg] at hd
  change 2*derivativeAtMinusOne p = _
  grind

/-- A nontrivial order-one necessary condition at the degenerate loop value. -/
theorem unitJones_traceDerivativesAtMinusOne (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    (burauTraceDerivativesAtMinusOne w).2 - (burauTraceDerivativesAtMinusOne w).1 =
      (-1 : Rat) ^ (-((writhe w + 1) / 2)) := by
  let k := (writhe w + 1) / 2
  have ht : (-1 : Rat) ≠ 0 := by decide
  let q : Polynomial := [(-k, 1), (1-k, 1)]
  have coeff : coefficient (loopWeightedTracePolynomial w) = coefficient q :=
    unitJones_loopWeightedTracePolynomial w knot unit
  have he := evaluate_congr (-1) (congrFun (derivative_congr coeff))
  have lhs : evaluate (-1) (derivative (loopWeightedTracePolynomial w)) =
      (burauTraceDerivativesAtMinusOne w).2 - (burauTraceDerivativesAtMinusOne w).1 := by
    have base : evaluate (-1) (derivative [(-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1)]) = 0 := by
      decide +kernel
    simp only [loopWeightedTracePolynomial, evaluate_derivative_addShift _ ht, base, burauTraceDerivativesAtMinusOne,
      derivativeAtMinusOne,
      Rat.intCast_one, Rat.one_mul, Rat.zpow_zero, Rat.zpow_one]
    rw [show (-1 : Rat)^((-1 : Int)-1) = 1 by decide +kernel,
      show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel]
    simp only [Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_one, Rat.intCast_zero,
      Rat.one_mul, Rat.mul_one, Rat.zero_mul, Rat.add_zero]
    grind
  have rhs : evaluate (-1) (derivative q) = (-1 : Rat)^(-k) := by
    simp only [q, derivative, evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.mul_one, Rat.add_zero, Rat.intCast_sub, Rat.intCast_one, Rat.intCast_neg]
    rw [show 1-k-1 = -k by omega, show -k-1 = -k + (-1) by omega, Rat.zpow_add ht,
      show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel]
    grind
  rw [lhs, rhs] at he
  exact he

/-- The second-order trace condition at minus one. The term from the second
derivative of the coefficient of the standard trace is retained. -/
theorem unitJones_traceSecondDerivativesAtMinusOne (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let k := (writhe w+1)/2
    6 - 2*standardBurauTrace (-1 : Rat) (-1) w +
      secondDerivativeAtMinusOne (foldedTracePolynomial w) -
        secondDerivativeAtMinusOne (standardTracePolynomial w) =
        2*(k : Rat)*(-1 : Rat)^(-k) := by
  let k := (writhe w+1)/2
  let q : Polynomial := [(-k,1),(1-k,1)]
  have ht : (-1 : Rat) ≠ 0 := by decide
  have coeff : coefficient (loopWeightedTracePolynomial w) = coefficient q :=
    unitJones_loopWeightedTracePolynomial w knot unit
  have he := evaluate_congr (-1) (congrFun (derivative_congr (derivative_congr coeff)))
  have lhs : evaluate (-1) (derivative (derivative (loopWeightedTracePolynomial w))) =
      6 - 2*standardBurauTrace (-1 : Rat) (-1) w +
        secondDerivativeAtMinusOne (foldedTracePolynomial w) -
          secondDerivativeAtMinusOne (standardTracePolynomial w) := by
    have base : evaluate (-1) (derivative (derivative [(-2,1),(-1,1),(0,1),(1,1),(2,1)])) = 6 := by
      decide +kernel
    simp only [loopWeightedTracePolynomial, evaluate_secondDerivative_addShift _ ht, base,
      secondDerivativeAtMinusOne, evaluate_standardTracePolynomial _ ht,
      show (-1 : Rat)⁻¹ = -1 by decide +kernel]
    rw [show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel,
      show (-1 : Rat)^((-1 : Int)-1) = 1 by decide +kernel,
      show (-1 : Rat)^((-1 : Int)-2) = -1 by decide +kernel]
    simp only [Rat.zpow_zero, Rat.zpow_one]
    grind
  have rhs : evaluate (-1) (derivative (derivative q)) = 2*(k : Rat)*(-1 : Rat)^(-k) := by
    simp only [q, derivative, evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.mul_one, Rat.add_zero, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_one, Rat.intCast_neg]
    rw [show -k-1-1 = -k+(-2) by omega, show 1-k-1-1 = -k+(-1) by omega,
      Rat.zpow_add ht, Rat.zpow_add ht, show (-1 : Rat)^(-2 : Int) = 1 by decide +kernel,
      show (-1 : Rat)^(-1 : Int) = -1 by decide +kernel]
    grind
  rw [lhs, rhs] at he
  exact he

/-- The same Laurent identity gives a positive specialization at 4. -/
theorem unitJones_traceAtFour (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    341/16 + (21/4) * standardBurauTrace (4 : Rat) (1/4) w + foldedBurauTrace 4 (1/4) w =
      5 * (4 : Rat) ^ (-((writhe w+1)/2)) := by
  let k := (writhe w+1)/2
  have h := evaluate_congr (4 : Rat) (congrFun (unitJones_loopWeightedTracePolynomial w knot unit))
  have ht : (4 : Rat) ≠ 0 := by decide
  rw [evaluate_loopWeightedTracePolynomial _ ht] at h
  change _ = evaluate 4 [(-k,1),(1-k,1)] at h
  have hl : (4 : Rat) + 4⁻¹ + 2 = 25/4 := by decide +kernel
  dsimp only at h
  rw [hl, show (4 : Rat)⁻¹ = 1/4 by decide +kernel,
    show (25/4 : Rat)^2 - 3*(25/4) + 1 = 341/16 by decide +kernel,
    show (25/4 : Rat)-1 = 21/4 by decide +kernel] at h
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, Rat.add_zero,
    show 1-k = (-k)+1 by omega, Rat.zpow_add_one ht] at h
  change _ = 5 * (4 : Rat)^(-k)
  grind

/-- The signed full twist on four strands, in the Laurent trace basis. -/
def signedFullTwistBasisWord (s : Sign) : BraidWord 3 :=
  let positive := (List.replicate 4 [⟨0,.positive⟩,⟨1,.positive⟩,⟨2,.positive⟩]).flatten
  match s with
  | .positive => positive
  | .negative => ArtinWord.inverseWord positive

private def twistedBasis {I : Type} [DecidableEq I] (e : Int) (i j : I) : Polynomial :=
  if j = i then [(e, 1)] else []

private theorem evaluate_twistedBasis {I : Type} [DecidableEq I] (t : Rat) (e : Int) (i j : I) :
    evaluate t (twistedBasis e i j) = t^e * supported i 1 j := by
  by_cases same : j = i <;>
    simp [twistedBasis, supported, same, evaluate, Rat.one_mul, Rat.mul_one, Rat.mul_zero, Rat.add_zero]

private theorem standardPoly_fullTwist (s : Sign) (i j : Fin 3) :
    polyWord (signedFullTwistBasisWord s) (polyBasis i) j = twistedBasis (4*s.exponent) i j := by
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem foldedPoly_fullTwist (s : Sign) (i j : Pairing) :
    polyWordFolded (signedFullTwistBasisWord s) (polyBasis2 i) j = twistedBasis (6*s.exponent) i j := by
  cases s <;> cases i <;> cases j <;> decide +kernel

/-- The signed full twist multiplies the reduced Burau basis by `t^(4*s)`. -/
theorem burauWord_fullTwist_basis (t : Rat) (ht : t ≠ 0) (s : Sign) (i j : Fin 3) :
    burauWord t t⁻¹ (signedFullTwistBasisWord s) (supported i 1) j = t^(4*s.exponent)*supported i 1 j := by
  have entry := congrFun (evaluate_polyWord t ht (signedFullTwistBasisWord s) (polyBasis i)) j
  rw [evaluate_polyBasis, standardPoly_fullTwist, evaluate_twistedBasis] at entry
  exact entry.symm

/-- The signed full twist multiplies the folded Burau basis by `t^(6*s)`. -/
theorem foldedBurauWord_fullTwist_basis (t : Rat) (ht : t ≠ 0) (s : Sign) (i j : Pairing) :
    foldedBurauWord t t⁻¹ (signedFullTwistBasisWord s) (supported i 1) j = t^(6*s.exponent)*supported i 1 j := by
  have entry := congrFun (evaluate_polyWordFolded_by (evaluate t) (fun d => t^d) rfl
    (evaluate_addShift t ht) (signedFullTwistBasisWord s) (polyBasis2 i)) j
  have basis : (fun k => evaluate t (polyBasis2 i k)) = supported i 1 := by
    funext k
    by_cases h : k = i <;> simp [polyBasis2, supported, h, evaluate, Rat.add_zero]
  rw [basis, foldedPoly_fullTwist, evaluate_twistedBasis, Rat.zpow_one, Lean.Grind.Field.zpow_neg_one] at entry
  exact entry.symm

end Jones.TL₄
