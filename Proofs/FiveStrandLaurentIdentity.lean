import Proofs.FiveStrandOneThrough
import Proofs.ArtinWord
import Proofs.SparseLaurentRingEvaluation

/-!
# The five-strand normalized trace as an integer Laurent polynomial

Specializing both block traces in a commutative ring commutes with
evaluation of their integer Laurent coefficients. Separation at the
fourth powers then extends the unit-Jones equation to all coefficients.
-/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

attribute [local instance] Lean.Grind.Ring.intCast

section

variable {K : Type} [CommRing K] [Inhabited K]
variable (weight : Int → K) (weightZero : weight 0 = 1)
variable (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)

private def polynomialBasis {n : Nat} (i j : Fin n) : Polynomial :=
  if j = i then [(0, 1)] else []

include weightZero in
omit [Inhabited K] in
private theorem weightedEval_polynomialBasis {n : Nat} (i j : Fin n) :
    weightedEval weight (polynomialBasis i j) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [polynomialBasis, h, weightZero, Ring.intCast_one,
    Semiring.add_zero, Semiring.one_mul]

private def burauPolynomialGenerator (c : Crossing 4) (u : Column4 Polynomial) : Column4 Polynomial :=
  fun j =>
    if j = c.index then
      let left := if j.val = 0 then [] else u ⟨j.val - 1, by omega⟩
      let right := if h : j.val + 1 < 4 then u ⟨j.val + 1, h⟩ else []
      match c.sign with
      | .positive => addShift (addShift right left 1 1) (u j) 1 (-1)
      | .negative => addShift (addShift left right (-1) 1) (u j) (-1) (-1)
    else u j

include weightAdd in
omit [Inhabited K] in
private theorem weightedEval_burauPolynomialGenerator
    (c : Crossing 4) (u : Column4 Polynomial) (j : Fin 4) :
    weightedEval weight (burauPolynomialGenerator c u j) =
      burauGenerator4 (weight 1) (weight (-1)) c (fun k => weightedEval weight (u k)) j := by
  obtain ⟨index, sign⟩ := c
  by_cases same : j = index
  · subst index
    by_cases left : j.val = 0 <;> by_cases right : j.val + 1 < 4 <;> cases sign <;>
      simp only [burauPolynomialGenerator, burauGenerator4, ite_true, left, right, dite_true,
        dite_false, ite_false, weightedEval_addShift weight weightAdd, Ring.intCast_one, Ring.intCast_neg, weightedEval_nil] <;> grind
  · simp [burauPolynomialGenerator, burauGenerator4, same]

private def burauPolynomialWord : BraidWord 4 → Column4 Polynomial → Column4 Polynomial
  | [], u => u
  | c :: w, u => burauPolynomialGenerator c (burauPolynomialWord w u)

include weightAdd in
omit [Inhabited K] in
private theorem weightedEval_burauPolynomialWord
    (w : BraidWord 4) (u : Column4 Polynomial) :
    (fun j => weightedEval weight (burauPolynomialWord w u j)) =
      burauWord4 (weight 1) (weight (-1)) w (fun j => weightedEval weight (u j)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    rw [burauPolynomialWord, weightedEval_burauPolynomialGenerator weight weightAdd, ih, burauWord4]

private def addPolynomials (p q : Polynomial) : Polynomial := addShift p q 0 1

include weightZero weightAdd in
omit [Inhabited K] in
private theorem weightedEval_addPolynomials (p q : Polynomial) :
    weightedEval weight (addPolynomials p q) = weightedEval weight p + weightedEval weight q := by
  simp [addPolynomials, weightedEval_addShift weight weightAdd, weightZero, Ring.intCast_one, Semiring.one_mul]

/-- Integer Laurent polynomial for the four-dimensional Burau trace. -/
def burauTracePolynomial (w : BraidWord 4) : Polynomial :=
  let diag (j : Fin 4) := burauPolynomialWord w (polynomialBasis j) j
  addPolynomials (addPolynomials (addPolynomials (diag 0) (diag 1)) (diag 2)) (diag 3)

include weightZero weightAdd in
omit [Inhabited K] in
theorem weightedEval_burauTracePolynomial (w : BraidWord 4) :
    weightedEval weight (burauTracePolynomial w) = standardBurauTrace4 (weight 1) (weight (-1)) w := by
  have atEntry (i j : Fin 4) := congrFun (weightedEval_burauPolynomialWord weight weightAdd w (polynomialBasis i)) j
  have basis (i : Fin 4) : (fun k => weightedEval weight (polynomialBasis i k)) = supported i 1 := by
    funext k
    exact weightedEval_polynomialBasis weight weightZero i k
  simp [burauTracePolynomial, weightedEval_addPolynomials weight weightZero weightAdd, standardBurauTrace4, sum4, basis] at atEntry ⊢
  simp only [atEntry]

private def throughPolynomialGenerator (u : Fin 5 → Polynomial) (c : Crossing 4) (p : Fin 5) : Polynomial :=
  let (e, k) := oneThroughCapData c.index p
  if e = 1 then
    addShift [] (u p) c.sign.exponent (-1)
  else
    let shift : Int := match c.sign with
      | .positive => if oneThroughGrade p = 0 then 0 else 1
      | .negative => if oneThroughGrade p = 0 then -1 else 0
    addShift (u p) (u k) shift 1

private theorem getPolyRow {α : Type} [Inhabited α] (f : Fin 5 → α) (j : Fin 5) :
    (Array.ofFn f)[j.val]! = f j := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

include weightZero weightAdd in
private theorem weightedEval_throughPolynomialGenerator
    (u : Fin 5 → Polynomial) (v : Array K) (lookup : ∀ j : Fin 5, v[j.val]! = weightedEval weight (u j))
    (c : Crossing 4) (j : Fin 5) :
    weightedEval weight (throughPolynomialGenerator u c j) = (oneThroughLaurentRowAdvance (weight 1) (weight (-1)) v c)[j.val]! := by
  rw [oneThroughLaurentRowAdvance, getPolyRow, throughPolynomialGenerator]
  obtain ⟨e, k⟩ := oneThroughCapData c.index j
  by_cases loop : e = 1 <;> cases c.sign <;> by_cases grade : oneThroughGrade j = 0 <;>
    simp [loop, grade, lookup, weightedEval_addShift weight weightAdd, Sign.exponent, Ring.intCast_one, Ring.intCast_neg,
      weightZero] <;> grind

include weightZero weightAdd in
private theorem weightedEval_throughPolynomialWord (w : BraidWord 4)
    (u : Fin 5 → Polynomial) (v : Array K) (lookup : ∀ j : Fin 5, v[j.val]! = weightedEval weight (u j))
    (j : Fin 5) :
    weightedEval weight ((w.foldl throughPolynomialGenerator u) j) = (oneThroughLaurentApplyRow (weight 1) (weight (-1)) v w)[j.val]! := by
  induction w generalizing u v with
  | nil => exact (lookup j).symm
  | cons c w ih => exact ih _ _ (fun k => (weightedEval_throughPolynomialGenerator weight weightZero weightAdd u v lookup c k).symm)

/-- Integer Laurent polynomial for the five-dimensional one-through-strand trace. -/
def oneThroughTracePolynomial (w : BraidWord 4) : Polynomial :=
  let diag (j : Fin 5) := (w.foldl throughPolynomialGenerator (polynomialBasis j)) j
  ((List.finRange 5).map diag).foldr addPolynomials []

include weightZero weightAdd in
omit [Inhabited K] in
private theorem weightedEval_foldPolynomials (polys : List Polynomial) :
    weightedEval weight (polys.foldr addPolynomials []) = (polys.map (weightedEval weight)).sum := by
  induction polys with
  | nil => rfl
  | cons p polys ih => simp [weightedEval_addPolynomials weight weightZero weightAdd, ih]

include weightZero weightAdd in
theorem weightedEval_oneThroughTracePolynomial (w : BraidWord 4) :
    weightedEval weight (oneThroughTracePolynomial w) = oneThroughLaurentTrace (weight 1) (weight (-1)) w := by
  rw [oneThroughTracePolynomial, weightedEval_foldPolynomials weight weightZero weightAdd, List.map_map, oneThroughLaurentTrace]
  congr 1
  apply List.map_congr_left
  intro j _
  apply weightedEval_throughPolynomialWord weight weightZero weightAdd
  intro k
  rw [oneThroughBasisRow_entry, weightedEval_polynomialBasis weight weightZero]

/-- The normalized combination of traces before restoring the writhe factor. -/
def reducedTracePolynomial (w : BraidWord 4) : Polynomial :=
  let p := burauTracePolynomial w
  let base : Polynomial := [(-2, 1), (0, 1), (2, 1)]
  addPolynomials (addShift (addShift base p (-1) 1) p 1 1) (oneThroughTracePolynomial w)

include weightZero weightAdd in
theorem weightedEval_reducedTracePolynomial (w : BraidWord 4) :
    weightedEval weight (reducedTracePolynomial w) =
      let t := weight 1
      let ti := weight (-1)
      let s := t+ti
      s*s-1+s*standardBurauTrace4 t ti w+oneThroughLaurentTrace t ti w := by
  have inverse : weight 1 * weight (-1) = 1 := by
    rw [← weightAdd, show (1 + -1 : Int) = 0 by decide, weightZero]
  have minus : weight (-2) = weight (-1)*weight (-1) := by
    rw [show (-2 : Int) = -1 + -1 by decide, weightAdd]
  have plus : weight 2 = weight 1*weight 1 := by
    rw [show (2 : Int) = 1 + 1 by decide, weightAdd]
  simp only [reducedTracePolynomial, weightedEval_addPolynomials weight weightZero weightAdd,
    weightedEval_addShift weight weightAdd, weightedEval_burauTracePolynomial weight weightZero weightAdd,
    weightedEval_oneThroughTracePolynomial weight weightZero weightAdd]
  simp only [weightedEval_cons, weightedEval_nil, Ring.intCast_one, Semiring.one_mul, weightZero, minus, plus]
  grind

end

/-- The normalized combination evaluated at reciprocal rational parameters. -/
theorem evaluate_reducedTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (reducedTracePolynomial w) =
      let s := t + t⁻¹
      s*s-1+s*standardBurauTrace4 t t⁻¹ w+oneThroughLaurentTrace t t⁻¹ w := by
  have formula := weightedEval_reducedTracePolynomial (fun e => t^e)
    (Rat.zpow_zero _) (Rat.zpow_add ht) w
  simpa only [weightedEval_eq_evaluate, Rat.zpow_one, Field.zpow_neg_one] using formula

/-- The normalized five-strand unit-Jones equation holds coefficient by coefficient. -/
theorem unitJones_reducedTracePolynomial (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    coefficient (reducedTracePolynomial w) = coefficient [(-(writhe w/2), 1)] := by
  apply coefficient_eq_of_power_evaluations _ _ (-4) (by decide)
  intro a ha
  let t := a^(-4 : Int)
  have ht : t ≠ 0 := by
    have inv : t * a^(4 : Int) = 1 := by
      rw [← Rat.zpow_add ha, show (-4 + 4 : Int) = 0 by decide, Rat.zpow_zero]
    intro zero
    simp [zero, Rat.zero_mul] at inv
  have ti : t⁻¹ = a^(4 : Int) := (Rat.zpow_neg a (-4)).symm
  rw [evaluate_reducedTracePolynomial _ ht, ti]
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, Rat.add_zero]
  exact unitJones_oneThroughLaurentConstraint a ha w knot unit

/-- Specialize the unit-Jones equation at an integer power map into a commutative ring. -/
theorem unitJones_traceConstraintInRing {K : Type} [CommRing K] [Inhabited K]
    (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    let t := weight 1
    let ti := weight (-1)
    let s := t+ti
    s*s-1+s*standardBurauTrace4 t ti w+oneThroughLaurentTrace t ti w =
      weight (-(writhe w/2)) := by
  have formula := weightedEval_reducedTracePolynomial weight weightZero weightAdd w
  dsimp only at formula ⊢
  rw [← formula, weightedEval_congr weight (congrFun (unitJones_reducedTracePolynomial w knot unit))]
  simp [Ring.intCast_one, Semiring.one_mul, Semiring.add_zero]

/-- The unit-Jones trace equation at every nonzero rational Burau parameter. -/
theorem unitJones_traceConstraintAtBurau (t : Rat) (ht : t ≠ 0) (w : BraidWord 4)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    let s := t+t⁻¹
    s*s-1+s*standardBurauTrace4 t t⁻¹ w+oneThroughLaurentTrace t t⁻¹ w =
      t^(-(writhe w/2)) := by
  have formula := evaluate_reducedTracePolynomial t ht w
  dsimp only at formula ⊢
  rw [← formula]
  rw [evaluate_congr t (congrFun (unitJones_reducedTracePolynomial w knot unit))]
  simp [evaluate, Rat.add_zero]

theorem evaluate_burauTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (burauTracePolynomial w) = standardBurauTrace4 t t⁻¹ w := by
  simpa only [weightedEval_eq_evaluate, Rat.zpow_one, Field.zpow_neg_one] using
    weightedEval_burauTracePolynomial (fun e => t^e) (Rat.zpow_zero _) (Rat.zpow_add ht) w

theorem evaluate_oneThroughTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (oneThroughTracePolynomial w) = oneThroughLaurentTrace t t⁻¹ w := by
  simpa only [weightedEval_eq_evaluate, Rat.zpow_one, Field.zpow_neg_one] using
    weightedEval_oneThroughTracePolynomial (fun e => t^e) (Rat.zpow_zero _) (Rat.zpow_add ht) w

private theorem evaluate_polynomialBasis {n : Nat} (t : Rat) (i j : Fin n) :
    evaluate t (polynomialBasis i j) = if j = i then 1 else 0 := by
  simpa only [weightedEval_eq_evaluate] using
    weightedEval_polynomialBasis (fun e => t^e) (Rat.zpow_zero _) i j

/-- A signed central full twist on five strands.
The positive word is the product of the four adjacent generators repeated
five times. -/
def fiveStrandFullTwist (s : Sign) : BraidWord 4 :=
  let positive := (List.replicate 5 ((List.finRange 4).map fun i => ⟨i,.positive⟩)).flatten
  match s with
  | .positive => positive
  | .negative => ArtinWord.inverseWord positive

/-- Each signed full twist contributes twenty signed crossings. -/
theorem fiveStrandFullTwist_writhe (s : Sign) :
    writhe (fiveStrandFullTwist s) = 20 * s.exponent := by
  cases s <;> decide +kernel

private def scaledBasis {n : Nat} (e : Int) (i j : Fin n) : Polynomial :=
  if j = i then [(e, 1)] else []

private theorem evaluate_scaledBasis {n : Nat} (t : Rat) (e : Int) (i j : Fin n) :
    evaluate t (scaledBasis e i j) = t^e * (if j = i then 1 else 0) := by
  by_cases same : j = i <;>
    simp [scaledBasis, same, evaluate, Rat.one_mul, Rat.mul_one, Rat.mul_zero, Rat.add_zero]

private theorem burauPolynomial_fullTwist (s : Sign) (i j : Fin 4) :
    burauPolynomialWord (fiveStrandFullTwist s) (polynomialBasis i) j =
      scaledBasis (5*s.exponent) i j := by
  cases s <;> rcases fin_four i with rfl | rfl | rfl | rfl <;>
    rcases fin_four j with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The full twist multiplies the reduced Burau basis by `t^(5*s)`. -/
theorem burauWord4_fullTwist_basis (t : Rat) (ht : t ≠ 0) (s : Sign) (i j : Fin 4) :
    burauWord4 t t⁻¹ (fiveStrandFullTwist s) (supported i 1) j =
      t^(5*s.exponent)*supported i 1 j := by
  have basis : (fun k => evaluate t (polynomialBasis i k)) = supported i 1 := by
    funext k
    exact evaluate_polynomialBasis t i k
  have entry := congrFun (weightedEval_burauPolynomialWord (fun e => t^e) (Rat.zpow_add ht)
    (fiveStrandFullTwist s) (polynomialBasis i)) j
  simp only [weightedEval_eq_evaluate, Rat.zpow_one, Field.zpow_neg_one] at entry
  rw [basis, burauPolynomial_fullTwist, evaluate_scaledBasis] at entry
  exact entry.symm

private theorem finFive (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

private theorem throughPolynomial_fullTwist (s : Sign) (i j : Fin 5) :
    ((fiveStrandFullTwist s).foldl throughPolynomialGenerator (polynomialBasis i)) j =
      scaledBasis (8*s.exponent) i j := by
  cases s <;> rcases finFive i with rfl | rfl | rfl | rfl | rfl <;>
    rcases finFive j with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The full twist multiplies the one-through basis by `t^(8*s)`. -/
theorem oneThroughLaurent_fullTwist_basis (t : Rat) (ht : t ≠ 0) (s : Sign) (i j : Fin 5) :
    (oneThroughLaurentApplyRow t t⁻¹ (oneThroughBasisRow i) (fiveStrandFullTwist s))[j.val]! =
      t^(8*s.exponent)*((oneThroughBasisRow (K := Rat) i)[j.val]!) := by
  have initial (k : Fin 5) : ((oneThroughBasisRow (K := Rat) i)[k.val]!) = evaluate t (polynomialBasis i k) := by
    rw [oneThroughBasisRow_entry, evaluate_polynomialBasis]
  have entry := weightedEval_throughPolynomialWord (fun e => t^e) (Rat.zpow_zero _) (Rat.zpow_add ht)
    (fiveStrandFullTwist s) (polynomialBasis i) (oneThroughBasisRow i) (fun k =>
      (initial k).trans (weightedEval_eq_evaluate _ _).symm) j
  simp only [weightedEval_eq_evaluate, Rat.zpow_one, Field.zpow_neg_one] at entry
  rw [← entry, throughPolynomial_fullTwist, evaluate_scaledBasis, oneThroughBasisRow_entry]

end Jones.TL₅
