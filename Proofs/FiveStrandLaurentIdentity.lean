import Proofs.FiveStrandOneThrough
import Proofs.ArtinWord

/-!
# The five-strand normalized trace as an integer Laurent polynomial

Specializing both block traces at reciprocal rational parameters commutes
with evaluation of their integer Laurent coefficients. Separation at the
fourth powers then extends the unit-Jones equation to all coefficients.
-/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private def polynomialBasis {n : Nat} (i j : Fin n) : Polynomial :=
  if j = i then [(0, 1)] else []

private theorem evaluate_polynomialBasis {n : Nat} (t : Rat) (i j : Fin n) :
    evaluate t (polynomialBasis i j) = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [polynomialBasis, h, evaluate, Rat.add_zero]

private def burauPolynomialGenerator (c : Crossing 4) (u : Column4 Polynomial) : Column4 Polynomial :=
  fun j =>
    if j = c.index then
      let left := if j.val = 0 then [] else u ⟨j.val - 1, by omega⟩
      let right := if h : j.val + 1 < 4 then u ⟨j.val + 1, h⟩ else []
      match c.sign with
      | .positive => addShift (addShift right left 1 1) (u j) 1 (-1)
      | .negative => addShift (addShift left right (-1) 1) (u j) (-1) (-1)
    else u j

private theorem evaluate_burauPolynomialGenerator (t : Rat) (ht : t ≠ 0)
    (c : Crossing 4) (u : Column4 Polynomial) (j : Fin 4) :
    evaluate t (burauPolynomialGenerator c u j) =
      burauGenerator4 t t⁻¹ c (fun k => evaluate t (u k)) j := by
  obtain ⟨index, sign⟩ := c
  by_cases same : j = index
  · subst index
    by_cases left : j.val = 0 <;> by_cases right : j.val + 1 < 4 <;> cases sign <;>
      simp only [burauPolynomialGenerator, burauGenerator4, ite_true, left, right, dite_true,
        dite_false, ite_false, evaluate_addShift _ ht, Rat.intCast_one, Rat.intCast_neg,
        Rat.zpow_one, Field.zpow_neg_one, show evaluate t [] = 0 from rfl] <;> grind
  · simp [burauPolynomialGenerator, burauGenerator4, same]

private def burauPolynomialWord : BraidWord 4 → Column4 Polynomial → Column4 Polynomial
  | [], u => u
  | c :: w, u => burauPolynomialGenerator c (burauPolynomialWord w u)

private theorem evaluate_burauPolynomialWord (t : Rat) (ht : t ≠ 0)
    (w : BraidWord 4) (u : Column4 Polynomial) :
    (fun j => evaluate t (burauPolynomialWord w u j)) =
      burauWord4 t t⁻¹ w (fun j => evaluate t (u j)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext j
    rw [burauPolynomialWord, evaluate_burauPolynomialGenerator t ht, ih, burauWord4]

private def addPolynomials (p q : Polynomial) : Polynomial := addShift p q 0 1

private theorem evaluate_addPolynomials (t : Rat) (ht : t ≠ 0) (p q : Polynomial) :
    evaluate t (addPolynomials p q) = evaluate t p + evaluate t q := by
  simp [addPolynomials, evaluate_addShift _ ht]

/-- Integer Laurent polynomial for the four-dimensional Burau trace. -/
def burauTracePolynomial (w : BraidWord 4) : Polynomial :=
  let diag (j : Fin 4) := burauPolynomialWord w (polynomialBasis j) j
  addPolynomials (addPolynomials (addPolynomials (diag 0) (diag 1)) (diag 2)) (diag 3)

theorem evaluate_burauTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (burauTracePolynomial w) = standardBurauTrace4 t t⁻¹ w := by
  have atEntry (i j : Fin 4) := congrFun (evaluate_burauPolynomialWord t ht w (polynomialBasis i)) j
  have basis (i : Fin 4) : (fun k => evaluate t (polynomialBasis i k)) = supported i 1 := by
    funext k
    exact evaluate_polynomialBasis t i k
  simp [burauTracePolynomial, evaluate_addPolynomials t ht, standardBurauTrace4, sum4, basis] at atEntry ⊢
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

private theorem evaluate_throughPolynomialGenerator (t : Rat) (ht : t ≠ 0)
    (u : Fin 5 → Polynomial) (v : Array Rat) (lookup : ∀ j : Fin 5, v[j.val]! = evaluate t (u j))
    (c : Crossing 4) (j : Fin 5) :
    evaluate t (throughPolynomialGenerator u c j) = (oneThroughLaurentRowAdvance t t⁻¹ v c)[j.val]! := by
  rw [oneThroughLaurentRowAdvance, getPolyRow, throughPolynomialGenerator]
  obtain ⟨e, k⟩ := oneThroughCapData c.index j
  by_cases loop : e = 1 <;> cases c.sign <;> by_cases grade : oneThroughGrade j = 0 <;>
    simp [loop, grade, lookup, evaluate_addShift _ ht, Sign.exponent, Rat.intCast_neg,
      Field.zpow_neg_one, show evaluate t [] = 0 from rfl] <;> grind

private theorem evaluate_throughPolynomialWord (t : Rat) (ht : t ≠ 0) (w : BraidWord 4)
    (u : Fin 5 → Polynomial) (v : Array Rat) (lookup : ∀ j : Fin 5, v[j.val]! = evaluate t (u j))
    (j : Fin 5) :
    evaluate t ((w.foldl throughPolynomialGenerator u) j) = (oneThroughLaurentApplyRow t t⁻¹ v w)[j.val]! := by
  induction w generalizing u v with
  | nil => exact (lookup j).symm
  | cons c w ih => exact ih _ _ (fun k => (evaluate_throughPolynomialGenerator t ht u v lookup c k).symm)

/-- Integer Laurent polynomial for the five-dimensional one-through-strand trace. -/
def oneThroughTracePolynomial (w : BraidWord 4) : Polynomial :=
  let diag (j : Fin 5) := (w.foldl throughPolynomialGenerator (polynomialBasis j)) j
  ((List.finRange 5).map diag).foldr addPolynomials []

private theorem evaluate_foldPolynomials (t : Rat) (ht : t ≠ 0) (polys : List Polynomial) :
    evaluate t (polys.foldr addPolynomials []) = (polys.map (evaluate t)).sum := by
  induction polys with
  | nil => rfl
  | cons p polys ih => simp [evaluate_addPolynomials t ht, ih]

theorem evaluate_oneThroughTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (oneThroughTracePolynomial w) = oneThroughLaurentTrace t t⁻¹ w := by
  rw [oneThroughTracePolynomial, evaluate_foldPolynomials _ ht, List.map_map, oneThroughLaurentTrace]
  congr 1
  apply List.map_congr_left
  intro j _
  apply evaluate_throughPolynomialWord t ht
  intro k
  rw [oneThroughBasisRow_entry, evaluate_polynomialBasis]

/-- The normalized combination of traces before restoring the writhe factor. -/
def reducedTracePolynomial (w : BraidWord 4) : Polynomial :=
  let p := burauTracePolynomial w
  let base : Polynomial := [(-2, 1), (0, 1), (2, 1)]
  addPolynomials (addShift (addShift base p (-1) 1) p 1 1) (oneThroughTracePolynomial w)

theorem evaluate_reducedTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 4) :
    evaluate t (reducedTracePolynomial w) =
      let s := t + t⁻¹
      s*s-1+s*standardBurauTrace4 t t⁻¹ w+oneThroughLaurentTrace t t⁻¹ w := by
  have inverse := Rat.mul_inv_cancel t ht
  have minus : t ^ (-2 : Int) = t⁻¹ * t⁻¹ := by
    rw [show (-2 : Int) = -1 + -1 by decide, Rat.zpow_add ht, Field.zpow_neg_one]
  have plus : t ^ (2 : Int) = t*t := by
    rw [show (2 : Int) = 1 + 1 by decide, Rat.zpow_add ht, Rat.zpow_one]
  simp only [reducedTracePolynomial, evaluate_addPolynomials t ht, evaluate_addShift _ ht,
    evaluate_burauTracePolynomial t ht, evaluate_oneThroughTracePolynomial t ht]
  simp only [evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.intCast_one, Rat.one_mul,
    minus, plus, Field.zpow_neg_one, Rat.zpow_zero, Rat.zpow_one]
  grind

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
  have entry := congrFun (evaluate_burauPolynomialWord t ht (fiveStrandFullTwist s) (polynomialBasis i)) j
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
  rw [← evaluate_throughPolynomialWord t ht _ _ _ initial, throughPolynomial_fullTwist,
    evaluate_scaledBasis, oneThroughBasisRow_entry]

end Jones.TL₅
