import Proofs.ThreeStrandBurauCoefficients
import Proofs.SparseLaurentEvaluation
import Proofs.ThreeStrandBurauDetection
import Proofs.TwoStrandDetection

/-!
# Specializing the three-strand trace formula

Store the Burau entries in the variable `t`. Under `t = A⁻⁴`,
their Laurent coefficients vanish away from multiples of four.
For unit Jones polynomial, this forces even writhe, and the bracket
trace in `t` must be a single monomial.
-/

namespace Jones.TL₃

open SparseLaurent
open ArtinWord (ofWord)
open BurauNormalForm (Matrix crossingMatrix reducedBurau)

private def inA (p : Polynomial) (e : Int) : Int :=
  if e % 4 = 0 then coefficient p (-(e / 4)) else 0

private theorem inA_addShift (p q : Polynomial) (d a e : Int) :
    inA (addShift p q d a) e = inA p e + a * inA q (e + 4 * d) := by
  have mod : (e + 4 * d) % 4 = e % 4 := by omega
  have div : -((e + 4 * d) / 4) = -(e / 4) - d := by omega
  simp only [inA, mod, div, coefficient_addShift]
  split <;> simp_all

private theorem inA_one (e : Int) : inA [(0, 1)] e = oneCoefficient e := by
  by_cases z : e = 0
  · subst e
    rfl
  · unfold inA
    split
    · rename_i h
      have n : -(e / 4) ≠ 0 := by omega
      simp [coefficient, n, oneCoefficient, z]
    · simp [oneCoefficient, z]

private theorem inA_zero (e : Int) : inA [] e = 0 := by
  simp [inA, coefficient]

private abbrev PolyColumn := Polynomial × Polynomial

private def coefficients (u : PolyColumn) : Column := (inA u.1, inA u.2)

private def polyCrossing (c : Crossing 2) (u : PolyColumn) : PolyColumn :=
  if c.index.val = 0 then
    match c.sign with
    | .positive => (addShift (addShift [] u.1 1 (-1)) u.2 0 1, u.2)
    | .negative => (addShift (addShift [] u.1 (-1) (-1)) u.2 (-1) 1, u.2)
  else
    match c.sign with
    | .positive => (u.1, addShift (addShift [] u.1 1 1) u.2 1 (-1))
    | .negative => (u.1, addShift (addShift [] u.1 0 1) u.2 (-1) (-1))

private theorem coefficients_polyCrossing (c : Crossing 2) (u : PolyColumn) :
    coefficients (polyCrossing c u) = crossingOp c (coefficients u) := by
  obtain ⟨index, sign⟩ := c
  by_cases z : index.val = 0 <;> cases sign <;> apply Prod.ext <;> funext e <;>
    simp [coefficients, polyCrossing, crossingOp, colAdd, colShift, capOp, z, Sign.exponent,
      inA_addShift, inA_zero, delta, shift, Int.sub_eq_add_neg, Int.add_assoc] <;> omega

private def polyColumn : BraidWord 2 → PolyColumn → PolyColumn
  | [], u => u
  | c :: w, u => polyCrossing c (polyColumn w u)

private theorem coefficients_polyColumn (w : BraidWord 2) (u : PolyColumn) :
    coefficients (polyColumn w u) = burauColumn w (coefficients u) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [polyColumn, coefficients_polyCrossing, ih, burauColumn]

private def polyX : PolyColumn := ([(0, 1)], [])
private def polyY : PolyColumn := ([], [(0, 1)])

private theorem coefficients_polyX : coefficients polyX = xAxis := by
  apply Prod.ext <;> funext e <;> simp [coefficients, polyX, xAxis, inA_one, inA_zero]

private theorem coefficients_polyY : coefficients polyY = yAxis := by
  apply Prod.ext <;> funext e <;> simp [coefficients, polyY, yAxis, inA_one, inA_zero]

private def extra : Polynomial := [(-1, 1), (1, 1)]

private def bracketTracePolynomial (w : BraidWord 2) : Polynomial :=
  addShift (addShift extra (polyColumn w polyX).1 0 1) (polyColumn w polyY).2 0 1

private theorem inA_extra (e : Int) :
    inA extra e = oneCoefficient (e - 4) + oneCoefficient (e + 4) := by
  unfold inA
  split
  · rename_i h
    have p : -(e / 4) = -1 ↔ e - 4 = 0 := by omega
    have q : -(e / 4) = 1 ↔ e + 4 = 0 := by omega
    simp [extra, coefficient, oneCoefficient, p, q]
  · have p : e - 4 ≠ 0 := by omega
    have q : e + 4 ≠ 0 := by omega
    simp [oneCoefficient, p, q]

private theorem inA_bracketTracePolynomial (w : BraidWord 2) (e : Int) :
    inA (bracketTracePolynomial w) e =
      burauTrace w e + (oneCoefficient (e - 4) + oneCoefficient (e + 4)) := by
  have hx := congrArg (fun u : Column => u.1 e) (coefficients_polyColumn w polyX)
  have hy := congrArg (fun u : Column => u.2 e) (coefficients_polyColumn w polyY)
  simp only [coefficients_polyX] at hx
  dsimp only [coefficients] at hx
  simp only [coefficients_polyY] at hy
  dsimp only [coefficients] at hy
  simp [bracketTracePolynomial, inA_addShift, hx, hy, inA_extra, burauTrace_diagonal]
  omega

private theorem unit_bracketTrace (w : BraidWord 2)
    (unit : jonesCoefficient ⟨2, w⟩ = oneCoefficient) :
    ∃ k : Int, writhe w = 2 * k ∧
      ∀ e, coefficient (bracketTracePolynomial w) e = coefficient [(-k, 1)] e := by
  have even : writhe w % 2 = 0 := by
    by_cases hEven : writhe w % 2 = 0
    · exact hEven
    · have h := congrFun unit 0
      rw [jonesCoefficient_burau, ← inA_bracketTracePolynomial] at h
      have nz : (2 * writhe w) % 4 ≠ 0 := by omega
      simp [inA, nz, oneCoefficient] at h
  let k := writhe w / 2
  have hk : writhe w = 2 * k := by dsimp [k]; omega
  refine ⟨k, hk, fun e => ?_⟩
  have h := congrFun unit (-(4 * (e + k)))
  rw [jonesCoefficient_burau, ← inA_bracketTracePolynomial, ite_eq_left even, Int.one_mul, hk,
    show -(4 * (e + k)) + 2 * (2 * k) = -(4 * e) by omega] at h
  have mod : (-(4 * e)) % 4 = 0 := by omega
  have div : -((-(4 * e)) / 4) = e := by omega
  have ze : -(4 * (e + k)) = 0 ↔ e = -k := by omega
  simpa [inA, mod, div, oneCoefficient, coefficient, ze] using h

private def columnValues (t : Rat) (u : PolyColumn) : Rat × Rat :=
  (evaluate t u.1, evaluate t u.2)

private def matrixValues (t : Rat) (u v : PolyColumn) : Matrix Rat :=
  ⟨(columnValues t u).1, (columnValues t v).1, (columnValues t u).2, (columnValues t v).2⟩

private theorem matrixValues_polyCrossing (t : Rat) (ht : t ≠ 0) (c : Crossing 2) (u v : PolyColumn) :
    matrixValues t (polyCrossing c u) (polyCrossing c v) =
      crossingMatrix t t⁻¹ c * matrixValues t u v := by
  obtain ⟨index, sign⟩ := c
  by_cases z : index.val = 0 <;> cases sign <;> apply Matrix.ext <;>
    simp [matrixValues, columnValues, polyCrossing, crossingMatrix, z, Matrix.mul_eq,
      Matrix.product, evaluate_addShift _ ht, show evaluate t [] = 0 from rfl,
      Rat.intCast_neg, Rat.zpow_zero, Rat.zpow_one,
      Lean.Grind.Field.zpow_neg_one, Rat.add_zero, Rat.zero_add, Rat.mul_one,
      Rat.one_mul, Rat.zero_mul, Rat.neg_mul]

private theorem reducedBurau_generator {K : Type} [Lean.Grind.CommRing K]
    (t ti : K) (h : t * ti = 1) (c : Crossing 2) :
    reducedBurau t ti h (ArtinWord.generator c.index c.sign) = crossingMatrix t ti c := by
  change crossingMatrix t ti ⟨c.index, c.sign⟩ * 1 = crossingMatrix t ti c
  rw [Matrix.mul_one]

private theorem matrixValues_polyColumn (t : Rat) (ht : t ≠ 0) (w : BraidWord 2) :
    matrixValues t (polyColumn w polyX) (polyColumn w polyY) =
      reducedBurau t t⁻¹ (Rat.mul_inv_cancel _ ht) (ofWord w) := by
  induction w with
  | nil =>
    apply Matrix.ext <;>
      simp [polyColumn, matrixValues, columnValues, polyX, polyY, evaluate, Rat.mul_one,
        Rat.add_zero] <;> rfl
  | cons c w ih =>
    rw [polyColumn, polyColumn, matrixValues_polyCrossing t ht, ih,
      ArtinWord.ofWord_cons, BurauNormalForm.reducedBurau_mul]
    rw [reducedBurau_generator _ _ _ c]

private theorem evaluate_bracketTracePolynomial (t : Rat) (ht : t ≠ 0) (w : BraidWord 2) :
    evaluate t (bracketTracePolynomial w) =
      t + t⁻¹ + (reducedBurau t t⁻¹ (Rat.mul_inv_cancel _ ht) (ofWord w)).trace := by
  rw [← matrixValues_polyColumn t ht]
  have extraValue : evaluate t extra = t + t⁻¹ := by
    simp [extra, evaluate, Lean.Grind.Field.zpow_neg_one, Rat.one_mul, Rat.add_zero, Rat.add_comm]
  simp only [bracketTracePolynomial, evaluate_addShift _ ht, extraValue, matrixValues, columnValues,
    Matrix.trace, Rat.intCast_one, Rat.zpow_zero, Rat.one_mul]
  exact Rat.add_assoc ..

private theorem times_two_power (q : Rat) (hq : q ≠ 0) (k : Int) :
    q ^ (2 * k) = (q * q) ^ k := by
  rw [show 2 * k = k + k by omega, Rat.zpow_add hq]
  cases k with
  | ofNat n => exact (Lean.Grind.CommSemiring.mul_pow q q n).symm
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : Nat) : Int) by omega]
    simp only [Rat.zpow_neg, Rat.zpow_natCast, Lean.Grind.CommSemiring.mul_pow, Rat.inv_mul_rev]

private theorem reducedBurau_inverse_eq (t inv other : Rat) (h : inv = other)
    (hi : t * inv = 1) (ho : t * other = 1) (w : ArtinWord 2) :
    reducedBurau t inv hi w = reducedBurau t other ho w := by
  subst other
  rfl

private theorem atFour_eq_one (w : BraidWord 2) (k : Int) (hk : writhe w = 2 * k)
    (mono : ∀ e, coefficient (bracketTracePolynomial w) e = coefficient [(-k, 1)] e) :
    BurauNormalForm.burauClosureAtFour (ofWord w) = 1 := by
  have ht : (4 : Rat) ≠ 0 := by decide
  have he := evaluate_congr 4 mono
  rw [evaluate_bracketTracePolynomial 4 ht] at he
  have dm := reducedBurau_inverse_eq 4 4⁻¹ (1 / 4) (by decide +kernel)
    (Rat.mul_inv_cancel _ ht) (by decide +kernel) (ofWord w)
  rw [dm, show (4 : Rat) + 4⁻¹ = 17 / 4 by decide +kernel] at he
  have value : 17 / 4 + (BurauNormalForm.atFour (ofWord w)).trace = (4 : Rat) ^ (-k) := by
    simpa [evaluate, Rat.one_mul, Rat.add_zero, BurauNormalForm.atFour] using he
  have hw : BurauNormalForm.writhe (ofWord w) = writhe w := rfl
  rw [BurauNormalForm.burauClosureAtFour, hw, hk, value,
    times_two_power (-2) (by decide), show (-2 : Rat) * (-2) = 4 by decide +kernel,
    ← Rat.zpow_add ht, show k + -k = 0 by omega, Rat.zpow_zero]

private def castMatrix (m : Matrix Int) : Matrix Rat :=
  ⟨(m.a : Rat), (m.b : Rat), (m.c : Rat), (m.d : Rat)⟩

private theorem castMatrix_mul (u v : Matrix Int) :
    castMatrix (u * v) = castMatrix u * castMatrix v := by
  apply Matrix.ext <;> simp [Matrix.mul_eq, Matrix.product, castMatrix, Rat.intCast_mul, Rat.intCast_add]

private theorem castMatrix_crossingMatrix (c : Crossing 2) :
    castMatrix (crossingMatrix (-1 : Int) (-1) c) = crossingMatrix (-1 : Rat) (-1) c := by
  obtain ⟨index, sign⟩ := c
  by_cases z : index.val = 0 <;> cases sign <;> simp [z, crossingMatrix] <;> rfl

private theorem castMatrix_atMinusOne (w : BraidWord 2) :
    castMatrix (BurauNormalForm.atMinusOne (ofWord w)) =
      reducedBurau (-1 : Rat) (-1) (by decide +kernel) (ofWord w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [ArtinWord.ofWord_cons, BurauNormalForm.atMinusOne_mul, castMatrix_mul, ih,
      BurauNormalForm.reducedBurau_mul]
    unfold BurauNormalForm.atMinusOne
    rw [reducedBurau_generator _ _ _ c, reducedBurau_generator _ _ _ c, castMatrix_crossingMatrix]

/-- The trace of the integral Burau specialization agrees with the
rational specialization at minus one. -/
theorem cast_atMinusOne_trace (w : BraidWord 2) :
    ((BurauNormalForm.atMinusOne (ofWord w)).trace : Rat) =
      (reducedBurau (-1 : Rat) (-1) (by decide +kernel) (ofWord w)).trace := by
  rw [← castMatrix_atMinusOne]
  simp [castMatrix,Matrix.trace,Rat.intCast_add]

private theorem atMinusOne_eq_one (w : BraidWord 2) (k : Int) (hk : writhe w = 2 * k)
    (mono : ∀ e, coefficient (bracketTracePolynomial w) e = coefficient [(-k, 1)] e) :
    BurauNormalForm.burauClosureSquareAtMinusOne (ofWord w) = 1 := by
  have he := evaluate_congr (-1) mono
  have ht : (-1 : Rat) ≠ 0 := by decide +kernel
  have inv : (-1 : Rat)⁻¹ = -1 := by decide +kernel
  have dm := reducedBurau_inverse_eq (-1) (-1)⁻¹ (-1) inv (Rat.mul_inv_cancel _ ht)
    (by decide +kernel) (ofWord w)
  rw [evaluate_bracketTracePolynomial (-1) ht, dm, inv, ← castMatrix_atMinusOne] at he
  let value := (BurauNormalForm.atMinusOne (ofWord w)).trace - 2
  have hc : (value : Rat) = (-1 : Rat) ^ (-k) := by
    simp [castMatrix, Matrix.trace, evaluate, Rat.one_mul, Rat.add_zero] at he
    simp [value, Matrix.trace]
    grind
  have square : value * value = 1 := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, hc, ← Rat.zpow_add (by decide : (-1 : Rat) ≠ 0),
      show -k + -k = 2 * (-k) by omega, times_two_power (-1) (by decide),
      show (-1 : Rat) * (-1) = 1 by decide +kernel]
    generalize -k = n
    cases n with
    | ofNat m => exact Lean.Grind.Semiring.one_pow m
    | negSucc m =>
      rw [show Int.negSucc m = -((m + 1 : Nat) : Int) by omega, Rat.zpow_neg,
        Rat.zpow_natCast, Lean.Grind.Semiring.one_pow]
      decide +kernel
  have hw : BurauNormalForm.writhe (ofWord w) = writhe w := rfl
  have even : BurauNormalForm.writhe (ofWord w) % 2 = 0 := by rw [hw, hk]; omega
  simpa only [BurauNormalForm.burauClosureSquareAtMinusOne, even, ↓reduceIte, Int.one_mul] using square

/-- Unit Jones coefficients give both of the specialized Burau tests. -/
theorem specializedBurau_of_unit (w : BraidWord 2)
    (unit : jonesCoefficient ⟨2,w⟩ = oneCoefficient) :
    BurauNormalForm.burauClosureSquareAtMinusOne (ofWord w) = 1 ∧
      BurauNormalForm.burauClosureAtFour (ofWord w) = 1 := by
  obtain ⟨k, even, mono⟩ := unit_bracketTrace w unit
  exact ⟨atMinusOne_eq_one w k even mono, atFour_eq_one w k even mono⟩

/-- The Jones coefficient function detects the unknot among all three-strand
braid closures. The proof uses the defining bracket states and Artin moves. -/
theorem threeStrand_detects_unknot (w : BraidWord 2)
    (unit : jonesCoefficient ⟨2, w⟩ = oneCoefficient) : IsUnknot ⟨2, w⟩ := by
  obtain ⟨minusOne, four⟩ := specializedBurau_of_unit w unit
  exact BurauNormalForm.detects_of_specialized_Burau w minusOne four

/-- A unit Jones polynomial forces any braid closure on at most three strands
to be the unknot. -/
theorem detectsUnknot_of_gaps_le_two (b : Braid) (bound : b.gaps ≤ 2)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  by_cases small : b.gaps ≤ 1
  · exact TwoStrand.detectsUnknot_of_gaps_le_one b small unit
  · obtain ⟨gaps, w⟩ := b
    change gaps ≤ 2 at bound
    change ¬gaps ≤ 1 at small
    have hg : gaps = 2 := by omega
    subst gaps
    exact threeStrand_detects_unknot w unit

end Jones.TL₃
