import Proofs.FourStrandJonesTrace
import Proofs.ThreeStrandBurauRepresentation

/-!
# Reciprocity of the folded Burau trace

A fixed two-by-two intertwiner exchanges the two reciprocal Burau
parameters up to the determinant factor. Its determinant is always
nonzero at a rational parameter.
-/

namespace Jones.TL₄

open BurauNormalForm (Matrix crossingMatrix)
open Lean.Grind

private def applyColumn (m : Matrix Rat) (u : Column2 Rat) : Column2 Rat
  | .parallel => m.a * u .parallel + m.b * u .nested
  | .nested => m.c * u .parallel + m.d * u .nested

private theorem applyColumn_mul (a b : Matrix Rat) (u : Column2 Rat) :
    applyColumn (a*b) u = applyColumn a (applyColumn b u) := by
  funext j
  cases j <;> simp only [applyColumn, Matrix.mul_eq, Matrix.product] <;> grind

private theorem applyColumn_one (u : Column2 Rat) : applyColumn 1 u = u := by
  funext j
  cases j <;> simp only [applyColumn, Matrix.one_eq, Matrix.scalar] <;> grind

private theorem applyColumn_crossingMatrix (t ti : Rat) (c : Crossing 2) (u : Column2 Rat) :
    applyColumn (crossingMatrix t ti c) u = burauGenerator2 t ti c u := by
  obtain ⟨index, sign⟩ := c
  funext j
  by_cases z : index.val = 0 <;> cases sign <;> cases j <;>
    simp [applyColumn, crossingMatrix, burauGenerator2, z] <;> grind

private def foldedMatrix (t ti : Rat) : BraidWord 3 → Matrix Rat
  | [] => 1
  | c :: w => crossingMatrix t ti (foldCrossing c) * foldedMatrix t ti w

private theorem applyColumn_foldedMatrix (t ti : Rat) (w : BraidWord 3) (u : Column2 Rat) :
    applyColumn (foldedMatrix t ti w) u = foldedBurauWord t ti w u := by
  induction w with
  | nil => exact applyColumn_one u
  | cons c w ih =>
    rw [foldedMatrix, applyColumn_mul, applyColumn_crossingMatrix, ih, foldedBurauWord]

private theorem trace_foldedMatrix (t ti : Rat) (w : BraidWord 3) :
    (foldedMatrix t ti w).trace = foldedBurauTrace t ti w := by
  rw [foldedBurauTrace, ← applyColumn_foldedMatrix, ← applyColumn_foldedMatrix]
  simp [Matrix.trace, applyColumn, supported]
  grind

/-- The folded block expressed as a two-by-two matrix in the
parallel and nested basis. -/
def foldedBurauMatrix (t ti : Rat) (w : BraidWord 3) : Matrix Rat := foldedMatrix t ti w

@[simp] theorem foldedBurauMatrix_nil (t ti : Rat) :
    foldedBurauMatrix t ti [] = 1 := rfl

theorem foldedBurauMatrix_cons (t ti : Rat) (c : Crossing 3) (w : BraidWord 3) :
    foldedBurauMatrix t ti (c::w) = crossingMatrix t ti (foldCrossing c)*foldedBurauMatrix t ti w :=
  rfl

theorem foldedBurauMatrix_trace (t ti : Rat) (w : BraidWord 3) :
    (foldedBurauMatrix t ti w).trace = foldedBurauTrace t ti w := trace_foldedMatrix t ti w

private def reciprocityMatrix (t : Rat) : Matrix Rat := ⟨-t,t+1,-(t+1),1⟩

private def reciprocityAdjugate (t : Rat) : Matrix Rat := ⟨1,-(t+1),t+1,-t⟩

private def reciprocityDeterminant (t : Rat) : Rat := t^2+t+1

private theorem reciprocityAdjugate_mul (t : Rat) :
    reciprocityAdjugate t * reciprocityMatrix t = Matrix.scalar (reciprocityDeterminant t) := by
  ext <;> simp only [reciprocityAdjugate, reciprocityMatrix, reciprocityDeterminant,
    Matrix.scalar, Matrix.mul_eq, Matrix.product] <;> grind

private theorem reciprocityMatrix_mul_adjugate (t : Rat) :
    reciprocityMatrix t * reciprocityAdjugate t = Matrix.scalar (reciprocityDeterminant t) := by
  ext <;> simp only [reciprocityAdjugate, reciprocityMatrix, reciprocityDeterminant,
    Matrix.scalar, Matrix.mul_eq, Matrix.product] <;> grind

private theorem reciprocityDeterminant_nonzero (t : Rat) : reciprocityDeterminant t ≠ 0 := by
  have sq : 0 ≤ (2*t+1)^2 := OrderedRing.sq_nonneg
  intro zero
  unfold reciprocityDeterminant at zero
  grind

private theorem scalar_comm (a : Rat) (m : Matrix Rat) :
    Matrix.scalar a * m = m * Matrix.scalar a := by
  ext <;> simp only [Matrix.scalar, Matrix.mul_eq, Matrix.product] <;> grind

private theorem reciprocity_crossing (t : Rat) (ht : t ≠ 0) (c : Crossing 2) :
    reciprocityMatrix t * crossingMatrix t t⁻¹ c =
      Matrix.scalar ((-t) ^ c.sign.exponent) * crossingMatrix t⁻¹ t c * reciprocityMatrix t := by
  have inv : t * t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  obtain ⟨index, sign⟩ := c
  by_cases z : index.val = 0 <;> cases sign <;> ext <;>
    simp [reciprocityMatrix, crossingMatrix, Matrix.mul_eq, Matrix.product,
      Matrix.scalar, Sign.exponent, z, Field.zpow_neg_one, Field.inv_neg] <;> grind

private theorem reciprocity_word (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    reciprocityMatrix t * foldedMatrix t t⁻¹ w =
      Matrix.scalar ((-t) ^ writhe w) * foldedMatrix t⁻¹ t w * reciprocityMatrix t := by
  induction w with
  | nil => simp [foldedMatrix, writhe, ← Matrix.one_eq]
  | cons c w ih =>
    have exponents : writhe (c :: w) = c.sign.exponent + writhe w := rfl
    have hc : (foldCrossing c).sign = c.sign := rfl
    let m := crossingMatrix t⁻¹ t (foldCrossing c)
    let q := Matrix.scalar ((-t) ^ c.sign.exponent)
    let r := Matrix.scalar ((-t) ^ writhe w)
    have hneg : -t ≠ 0 := by grind
    rw [foldedMatrix, ← Matrix.mul_assoc, reciprocity_crossing t ht, hc,
      Matrix.mul_assoc (q*m), ih, ← Matrix.mul_assoc (q*m), exponents, Rat.zpow_add hneg,
      ← Matrix.scalar_mul, foldedMatrix]
    change (q*m)*(r*foldedMatrix t⁻¹ t w)*reciprocityMatrix t =
      (q*r)*(m*foldedMatrix t⁻¹ t w)*reciprocityMatrix t
    rw [← Matrix.mul_assoc (q*m) r, Matrix.mul_assoc q m r, ← scalar_comm _ m,
      ← Matrix.mul_assoc q r m, Matrix.mul_assoc (q*r) m]

/-- At nonzero rational parameters, exchanging t and its inverse changes the
folded Burau trace by the determinant factor. -/
theorem foldedBurauTrace_reciprocal (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    foldedBurauTrace t t⁻¹ w = (-t)^writhe w * foldedBurauTrace t⁻¹ t w := by
  let a := foldedMatrix t t⁻¹ w
  let b := foldedMatrix t⁻¹ t w
  let p := reciprocityMatrix t
  let q := reciprocityAdjugate t
  let z := (-t)^writhe w
  let d := reciprocityDeterminant t
  have h := congrArg (fun m => Matrix.trace (m*q)) (reciprocity_word t ht w)
  change Matrix.trace ((p*a)*q) = Matrix.trace (((Matrix.scalar z*b)*p)*q) at h
  have lhs : Matrix.trace ((p*a)*q) = d*a.trace := by
    rw [Matrix.mul_assoc, Matrix.trace_comm p, Matrix.mul_assoc a]
    change Matrix.trace (a * (reciprocityAdjugate t * reciprocityMatrix t)) = _
    rw [reciprocityAdjugate_mul, Matrix.trace_comm, Matrix.trace_scalar_mul]
  have rhs : Matrix.trace (((Matrix.scalar z*b)*p)*q) = d*(z*b.trace) := by
    rw [Matrix.mul_assoc (Matrix.scalar z*b)]
    change Matrix.trace ((Matrix.scalar z*b) * (reciprocityMatrix t * reciprocityAdjugate t)) = _
    rw [reciprocityMatrix_mul_adjugate, Matrix.trace_comm, Matrix.trace_scalar_mul, Matrix.trace_scalar_mul]
  rw [lhs,rhs] at h
  have hd : d ≠ 0 := reciprocityDeterminant_nonzero t
  have traces : a.trace = z * b.trace := by grind
  simpa only [a,b,z,trace_foldedMatrix] using traces

end Jones.TL₄
