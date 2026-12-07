import Proofs.FourStrandUnitConstraints
import Proofs.FifthPowerLaurentDeterminant

/-!
# Reciprocity of the standard four-strand Burau characteristic polynomial

The matrix on exterior squares is intertwined with the original Burau
matrix at the reciprocal parameter. The intertwiner is the transpose of
the tridiagonal matrix of the three rank-one generator rows. Its determinant
vanishes at `t = -1`, so the direct argument uses regular rational parameters.

For a unit-Jones knot, the two loop-weighted trace equations at reciprocal
parameters eliminate the folded trace and determine `det (I - B)` from writhe.
-/

namespace Jones.TL₄

open Lean.Grind

private abbrev M₃ := Fin 3 → Column3 Rat

private def dot3 (a b : Column3 Rat) : Rat := a 0*b 0+a 1*b 1+a 2*b 2
private def applyMatrix (m : M₃) (u : Column3 Rat) : Column3 Rat := fun i => dot3 (m i) u
private def mulMatrix (m n : M₃) : M₃ := fun i j => applyMatrix m (fun k => n k j) i
private def identityMatrix : M₃ := fun i j => if i = j then 1 else 0
private def traceMatrix (m : M₃) : Rat := m 0 0+m 1 1+m 2 2
private def scaleMatrix (q : Rat) (m : M₃) : M₃ := fun i j => q*m i j
private def transposeMatrix (m : M₃) : M₃ := fun i j => m j i

private theorem matrix_mul_assoc (a b c : M₃) : mulMatrix (mulMatrix a b) c = mulMatrix a (mulMatrix b c) := by
  funext i j
  simp only [mulMatrix, applyMatrix, dot3]
  grind

private theorem identity_mul_matrix (a : M₃) : mulMatrix identityMatrix a = a := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> simp [mulMatrix, applyMatrix, dot3, identityMatrix] <;> grind

private theorem matrix_mul_identity (a : M₃) : mulMatrix a identityMatrix = a := by
  funext i j
  rcases fin_three j with rfl | rfl | rfl <;> simp [mulMatrix, applyMatrix, dot3, identityMatrix] <;> grind

private theorem apply_matrix_mul (m n : M₃) (u : Column3 Rat) : applyMatrix (mulMatrix m n) u = applyMatrix m (applyMatrix n u) := by
  funext i
  simp only [mulMatrix, applyMatrix, dot3]
  grind

private theorem apply_identity (u : Column3 Rat) : applyMatrix identityMatrix u = u := by
  funext i
  rcases fin_three i with rfl | rfl | rfl <;> simp [applyMatrix, dot3, identityMatrix] <;> grind

private theorem apply_supported (m : M₃) (j : Fin 3) : applyMatrix m (supported j 1) = fun i => m i j := by
  funext i
  rcases fin_three j with rfl | rfl | rfl <;> simp [applyMatrix, dot3, supported] <;> grind

private theorem trace_mul_comm (a b : M₃) : traceMatrix (mulMatrix a b) = traceMatrix (mulMatrix b a) := by
  simp only [traceMatrix, mulMatrix, applyMatrix, dot3]
  grind

private theorem trace_scale (q : Rat) (m : M₃) : traceMatrix (scaleMatrix q m) = q*traceMatrix m := by
  simp only [traceMatrix, scaleMatrix]
  grind

private theorem mul_scale_left (q : Rat) (a b : M₃) : mulMatrix (scaleMatrix q a) b = scaleMatrix q (mulMatrix a b) := by
  funext i j
  simp only [mulMatrix, applyMatrix, dot3, scaleMatrix]
  grind

private theorem mul_scale_right (q : Rat) (a b : M₃) : mulMatrix a (scaleMatrix q b) = scaleMatrix q (mulMatrix a b) := by
  funext i j
  simp only [mulMatrix, applyMatrix, dot3, scaleMatrix]
  grind

private theorem scale_scale (q r : Rat) (m : M₃) : scaleMatrix q (scaleMatrix r m) = scaleMatrix (q*r) m := by
  funext i j
  simp [scaleMatrix, Rat.mul_assoc]

private def cross3 (u v : Column3 Rat) (i : Fin 3) : Rat :=
  if i = 0 then u 1*v 2-u 2*v 1 else if i = 1 then u 2*v 0-u 0*v 2 else u 0*v 1-u 1*v 0

private def wedge₃ (m : M₃) (i j : Fin 3) : Rat :=
  if j = 0 then cross3 (fun k => m k 1) (fun k => m k 2) i
  else if j = 1 then cross3 (fun k => m k 2) (fun k => m k 0) i
  else cross3 (fun k => m k 0) (fun k => m k 1) i

private theorem cross_apply (m : M₃) (u v : Column3 Rat) :
    cross3 (applyMatrix m u) (applyMatrix m v) = applyMatrix (wedge₃ m) (cross3 u v) := by
  funext i
  rcases fin_three i with rfl | rfl | rfl <;> simp [cross3, applyMatrix, wedge₃, dot3] <;> grind

private theorem wedge_mul (m n : M₃) : wedge₃ (mulMatrix m n) = mulMatrix (wedge₃ m) (wedge₃ n) := by
  funext i j
  rcases fin_three j with rfl | rfl | rfl <;>
    simp [wedge₃, mulMatrix, cross_apply]

private theorem wedge_identity : wedge₃ identityMatrix = identityMatrix := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private def genMat (t ti : Rat) (c : Crossing 3) : M₃ := fun i j =>
  burauGenerator t ti c (supported j 1) i

private theorem apply_genMat (t ti : Rat) (c : Crossing 3) (u : Column3 Rat) :
    applyMatrix (genMat t ti c) u = burauGenerator t ti c u := by
  funext i
  obtain ⟨index, sign⟩ := c
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three index with rfl | rfl | rfl <;>
    cases sign <;> simp [genMat, applyMatrix, dot3, burauGenerator, supported] <;> grind

private def wordMat (t ti : Rat) : BraidWord 3 → M₃
  | [] => identityMatrix
  | c::w => mulMatrix (genMat t ti c) (wordMat t ti w)

private theorem apply_wordMat (t ti : Rat) (w : BraidWord 3) (u : Column3 Rat) :
    applyMatrix (wordMat t ti w) u = burauWord t ti w u := by
  induction w with
  | nil => exact apply_identity u
  | cons c w ih => rw [wordMat, apply_matrix_mul, apply_genMat, ih, burauWord]

private theorem trace_wordMat (t ti : Rat) (w : BraidWord 3) :
    traceMatrix (wordMat t ti w) = standardBurauTrace t ti w := by
  simp only [traceMatrix, standardBurauTrace, ← apply_wordMat, apply_supported]

private def pairingMatrix (t : Rat) : M₃ := fun i j =>
  if i = j then -(t+1) else if i.val+1 = j.val then t else if j.val+1 = i.val then 1 else 0

private def adjPairing (t : Rat) : M₃ := transposeMatrix (wedge₃ (pairingMatrix t))
private def detPairing (t : Rat) : Rat := -(t+1)*(t*t+1)

private theorem pair_adj (t : Rat) : mulMatrix (pairingMatrix t) (adjPairing t) = scaleMatrix (detPairing t) identityMatrix := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [mulMatrix, applyMatrix, dot3, pairingMatrix, adjPairing, detPairing, wedge₃, transposeMatrix, cross3, scaleMatrix, identityMatrix] <;> grind

private theorem adj_pair (t : Rat) : mulMatrix (adjPairing t) (pairingMatrix t) = scaleMatrix (detPairing t) identityMatrix := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [mulMatrix, applyMatrix, dot3, pairingMatrix, adjPairing, detPairing, wedge₃, transposeMatrix, cross3, scaleMatrix, identityMatrix] <;> grind

private theorem pair_det_nonzero (t : Rat) (ht : t ≠ -1) : detPairing t ≠ 0 := by
  have square : 0 ≤ t*t := by simpa [Lean.Grind.Semiring.pow_succ] using (OrderedRing.sq_nonneg (a := t))
  have first : -(t+1) ≠ 0 := by grind
  have second : t*t+1 ≠ 0 := by grind
  intro zero
  exact (Rat.mul_eq_zero.mp zero).elim first second

private theorem wedge_generator (t : Rat) (ht : t ≠ 0) (c : Crossing 3) :
    mulMatrix (wedge₃ (genMat t t⁻¹ c)) (pairingMatrix t) =
      scaleMatrix ((-t)^c.sign.exponent) (mulMatrix (pairingMatrix t) (genMat t⁻¹ t c)) := by
  have inv : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  funext i j
  obtain ⟨index, sign⟩ := c
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    rcases fin_three index with rfl | rfl | rfl <;> cases sign <;>
    simp [mulMatrix, applyMatrix, dot3, wedge₃, cross3, genMat, pairingMatrix, scaleMatrix,
      burauGenerator, supported, Sign.exponent, Field.zpow_neg_one, Field.inv_neg] <;> grind

private theorem wedge_word (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    mulMatrix (wedge₃ (wordMat t t⁻¹ w)) (pairingMatrix t) =
      scaleMatrix ((-t)^writhe w) (mulMatrix (pairingMatrix t) (wordMat t⁻¹ t w)) := by
  induction w with
  | nil =>
    simp only [wordMat, wedge_identity, identity_mul_matrix, matrix_mul_identity, writhe, List.map_nil, List.sum_nil,
      Rat.zpow_zero]
    funext i j
    simp [scaleMatrix]
  | cons c w ih =>
    have base : -t ≠ 0 := by grind
    rw [wordMat, wedge_mul, matrix_mul_assoc, ih, mul_scale_right, ← matrix_mul_assoc, wedge_generator t ht,
      mul_scale_left, scale_scale, matrix_mul_assoc, wordMat,
      show writhe (c :: w) = c.sign.exponent + writhe w from rfl,
      Rat.zpow_add base, Rat.mul_comm ((-t)^writhe w)]

/-- The sum of the three principal two-by-two minors of the standard
four-strand Burau action. This is the linear coefficient of its
characteristic polynomial. -/
def standardBurauSecondCoefficient (t ti : Rat) (w : BraidWord 3) : Rat :=
  traceMatrix (wedge₃ (wordMat t ti w))

/-- The second characteristic coefficient is the standard Burau trace
at the reciprocal parameter multiplied by the Burau determinant factor. -/
theorem standardBurauSecondCoefficient_reciprocal (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) : standardBurauSecondCoefficient t t⁻¹ w =
      (-t)^writhe w * standardBurauTrace t⁻¹ t w := by
  let a := wedge₃ (wordMat t t⁻¹ w)
  let b := wordMat t⁻¹ t w
  let p := pairingMatrix t
  let q := adjPairing t
  let d := detPairing t
  let z := (-t)^writhe w
  have h := congrArg (fun m => traceMatrix (mulMatrix m q)) (wedge_word t ht w)
  change traceMatrix (mulMatrix (mulMatrix a p) q) = traceMatrix (mulMatrix (scaleMatrix z (mulMatrix p b)) q) at h
  have left : traceMatrix (mulMatrix (mulMatrix a p) q) = d*traceMatrix a := by
    rw [matrix_mul_assoc]
    change traceMatrix (mulMatrix a (mulMatrix (pairingMatrix t) (adjPairing t))) = _
    rw [pair_adj, mul_scale_right, matrix_mul_identity, trace_scale]
  have right : traceMatrix (mulMatrix (scaleMatrix z (mulMatrix p b)) q) = d*(z*traceMatrix b) := by
    rw [mul_scale_left, trace_scale, trace_mul_comm (mulMatrix p b) q, ← matrix_mul_assoc]
    change z * traceMatrix (mulMatrix (mulMatrix (adjPairing t) (pairingMatrix t)) b) = _
    rw [adj_pair, mul_scale_left, identity_mul_matrix, trace_scale]
    grind
  rw [left, right] at h
  have hd : d ≠ 0 := pair_det_nonzero t hne
  have traceEq : traceMatrix a = z*traceMatrix b := by grind
  simpa only [a,b,z,standardBurauSecondCoefficient,trace_wordMat] using traceEq

private def det₃ (m : M₃) : Rat := dot3 (fun i => m i 0) (fun i => wedge₃ m i 0)

private theorem det_generator_mul (t : Rat) (ht : t ≠ 0) (c : Crossing 3) (m : M₃) :
    det₃ (mulMatrix (genMat t t⁻¹ c) m) = (-t)^c.sign.exponent * det₃ m := by
  have inv : t * t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  obtain ⟨index, sign⟩ := c
  rcases fin_three index with rfl | rfl | rfl <;> cases sign <;>
    simp [det₃, mulMatrix, applyMatrix, dot3, wedge₃, cross3, genMat,
      burauGenerator, supported, Sign.exponent, Field.zpow_neg_one, Field.inv_neg] <;> grind

private theorem det_wordMat (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    det₃ (wordMat t t⁻¹ w) = (-t)^writhe w := by
  have neg : -t ≠ 0 := by grind
  induction w with
  | nil =>
    change det₃ identityMatrix = (-t)^(0 : Int)
    rw [Rat.zpow_zero]
    decide +kernel
  | cons c w ih =>
    rw [wordMat, det_generator_mul t ht, ih,
      show writhe (c :: w) = c.sign.exponent + writhe w from rfl, Rat.zpow_add neg]

private theorem wordMat_append (t ti : Rat) (u v : BraidWord 3) :
    wordMat t ti (u ++ v) = mulMatrix (wordMat t ti u) (wordMat t ti v) := by
  induction u with
  | nil => exact (identity_mul_matrix _).symm
  | cons c u ih =>
    simp only [List.cons_append,wordMat,ih,matrix_mul_assoc]

private def fifthMatrix (m : M₃) : M₃ :=
  mulMatrix m (mulMatrix m (mulMatrix m (mulMatrix m m)))

private theorem wordMat_fifth (t ti : Rat) (w : BraidWord 3) :
    wordMat t ti (List.replicate 5 w).flatten = fifthMatrix (wordMat t ti w) := by
  simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,
    wordMat_append,wordMat,matrix_mul_identity,fifthMatrix]

private theorem trace_fifthMatrix (m : M₃) :
    traceMatrix (fifthMatrix m) = MatrixTraceDerivatives.fifthPowerSum
      (traceMatrix m) (traceMatrix (wedge₃ m)) (det₃ m) := by
  simp [fifthMatrix,mulMatrix,applyMatrix,dot3,traceMatrix,wedge₃,cross3,det₃,
    MatrixTraceDerivatives.fifthPowerSum]
  grind only

private theorem wedge_wedge (m : M₃) : wedge₃ (wedge₃ m) = scaleMatrix (det₃ m) m := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [wedge₃,cross3,scaleMatrix,det₃,dot3] <;> grind only

private theorem det_wedge (m : M₃) : det₃ (wedge₃ m) = (det₃ m)^2 := by
  rw [det₃,wedge_wedge]
  simp [dot3,scaleMatrix,det₃,wedge₃,cross3]
  grind only

/-- The standard Burau trace of a fifth power is the fifth Newton
sum of the seed characteristic coefficients. -/
theorem standardBurauTrace_five (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    standardBurauTrace t t⁻¹ (List.replicate 5 w).flatten = MatrixTraceDerivatives.fifthPowerSum
      (standardBurauTrace t t⁻¹ w) (standardBurauSecondCoefficient t t⁻¹ w) ((-t)^writhe w) := by
  rw [← trace_wordMat t t⁻¹ (List.replicate 5 w).flatten,wordMat_fifth,trace_fifthMatrix,
    trace_wordMat,det_wordMat t ht]
  rfl

/-- The determinant of the identity minus a scalar times the fifth
Burau power depends only on the three seed characteristic coefficients.
The scalar in the power is `q^5`. -/
theorem standardBurau_fifthDeterminant (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) (q : Rat) :
    let power := (List.replicate 5 w).flatten
    1-q^5*standardBurauTrace t t⁻¹ power+q^10*standardBurauSecondCoefficient t t⁻¹ power
      -q^15*(-t)^writhe power = MatrixTraceDerivatives.fifthDeterminant
      (q*standardBurauTrace t t⁻¹ w) (q^2*standardBurauSecondCoefficient t t⁻¹ w)
      (q^3*(-t)^writhe w) := by
  let m := wordMat t t⁻¹ w
  let a := traceMatrix m
  let b := traceMatrix (wedge₃ m)
  let d := det₃ m
  let power := (List.replicate 5 w).flatten
  have trace : standardBurauTrace t t⁻¹ power = MatrixTraceDerivatives.fifthPowerSum a b d := by
    rw [standardBurauTrace_five t ht, ← trace_wordMat t t⁻¹ w,← det_wordMat t ht w]
    rfl
  have second : standardBurauSecondCoefficient t t⁻¹ power =
      MatrixTraceDerivatives.fifthPowerSum b (a*d) (d^2) := by
    unfold standardBurauSecondCoefficient
    rw [wordMat_fifth,show wedge₃ (fifthMatrix m) = fifthMatrix (wedge₃ m) by
      simp only [fifthMatrix,wedge_mul],trace_fifthMatrix,wedge_wedge,det_wedge,trace_scale]
    rw [Rat.mul_comm (det₃ m)]
  have wpower : writhe power = 5*writhe w := by
    have append (u v : BraidWord 3) : writhe (u++v) = writhe u+writhe v := by simp [writhe]
    dsimp only [power]
    simp only [List.replicate_succ,List.replicate_zero,List.flatten_cons,List.flatten_nil,append]
    change writhe w+(writhe w+(writhe w+(writhe w+(writhe w+0)))) = 5*writhe w
    omega
  have determinant : (-t)^writhe power = d^5 := by
    have h : -t ≠ 0 := by grind
    change (-t)^writhe power = (det₃ (wordMat t t⁻¹ w))^5
    rw [det_wordMat t ht,wpower,Int.mul_comm]
    simp only [show ∀ x : Int, x*5 = x+x+x+x+x by omega,Rat.zpow_add h,Rat.pow_succ,
      Rat.pow_zero,Rat.one_mul]
  change 1-q^5*standardBurauTrace t t⁻¹ power+q^10*standardBurauSecondCoefficient t t⁻¹ power-
    q^15*(-t)^writhe power = MatrixTraceDerivatives.fifthDeterminant
      (q*standardBurauTrace t t⁻¹ w) (q^2*standardBurauSecondCoefficient t t⁻¹ w) (q^3*(-t)^writhe w)
  rw [trace,second,determinant,← trace_wordMat t t⁻¹ w,← det_wordMat t ht w]
  change _ = MatrixTraceDerivatives.fifthDeterminant (q*a) (q^2*b) (q^3*d)
  simp only [MatrixTraceDerivatives.fifthDeterminant,MatrixTraceDerivatives.fifthPowerSum]
  grind only

private theorem det_scaled_eye_sub (x : Rat) (m : M₃) :
    det₃ (fun i j => x*identityMatrix i j-m i j) = x^3-traceMatrix m*x^2+traceMatrix (wedge₃ m)*x-det₃ m := by
  simp [det₃, dot3, traceMatrix, wedge₃, cross3, identityMatrix]
  grind

/-- The characteristic polynomial of the standard Burau matrix evaluated at `x`. -/
def standardBurauCharacteristicValue (t ti : Rat) (w : BraidWord 3) (x : Rat) : Rat :=
  det₃ (fun i j => x*identityMatrix i j-wordMat t ti w i j)

/-- The two trace coefficients in the standard Burau characteristic polynomial
are determined by standard traces at reciprocal parameters. -/
theorem standardBurauCharacteristicValue_reciprocal (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (x : Rat) : standardBurauCharacteristicValue t t⁻¹ w x =
      x^3-standardBurauTrace t t⁻¹ w*x^2+
        ((-t)^writhe w*standardBurauTrace t⁻¹ t w)*x-(-t)^writhe w := by
  rw [standardBurauCharacteristicValue, det_scaled_eye_sub, det_wordMat t ht, trace_wordMat]
  change _ - _ * _ + standardBurauSecondCoefficient t t⁻¹ w * _ - _ = _
  rw [standardBurauSecondCoefficient_reciprocal t ht hne]

/-- The determinant of the identity minus the standard Burau matrix. -/
def standardBurauDeterminantOfOneSub (t ti : Rat) (w : BraidWord 3) : Rat :=
  standardBurauCharacteristicValue t ti w 1

private theorem unit_loop_identity (t : Rat) (ht : t ≠ 0) (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let s := t+t⁻¹
    let k := (writhe w+1)/2
    s*s+s-1+(s+1)*standardBurauTrace t t⁻¹ w+foldedBurauTrace t t⁻¹ w = (1+t)*t^(-k) := by
  let k := (writhe w+1)/2
  have h := SparseLaurent.evaluate_congr t
    (congrFun (unitJones_loopWeightedTracePolynomial w knot unit))
  rw [evaluate_loopWeightedTracePolynomial _ ht] at h
  change _ = SparseLaurent.evaluate t [(-k,1),(1-k,1)] at h
  simp only [SparseLaurent.evaluate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.intCast_one, Rat.one_mul, Rat.add_zero, show 1-k = (-k)+1 by omega, Rat.zpow_add_one ht] at h
  change _ = (1+t)*t^(-k)
  grind

/-- When the four-strand closure is a unit-Jones knot, the determinant of
identity minus its Burau matrix depends only on the writhe. The folded trace
is eliminated using the loop-weighted equation at reciprocal parameters. -/
theorem unitJones_standardBurauDeterminantOfOneSub (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let s := t+t⁻¹
    let k := (writhe w+1)/2
    let d := (-t)^writhe w
    (s+1) * standardBurauDeterminantOfOneSub t t⁻¹ w =
      s*(s+2)*(1-d)+d*(1+t⁻¹)*(t⁻¹)^(-k)-(1+t)*t^(-k) := by
  let s := t+t⁻¹
  let k := (writhe w+1)/2
  let d := (-t)^writhe w
  let a := standardBurauTrace t t⁻¹ w
  let b := standardBurauTrace t⁻¹ t w
  let c := foldedBurauTrace t t⁻¹ w
  let e := foldedBurauTrace t⁻¹ t w
  have h := unit_loop_identity t ht w knot unit
  have hInv := unit_loop_identity t⁻¹ (by grind) w knot unit
  change s*s+s-1+(s+1)*a+c = (1+t)*t^(-k) at h
  rw [Rat.inv_inv, Rat.add_comm (t⁻¹) t] at hInv
  change s*s+s-1+(s+1)*b+e = (1+t⁻¹)*(t⁻¹)^(-k) at hInv
  have folded : c = d*e := foldedBurauTrace_reciprocal t ht w
  have determinant : standardBurauDeterminantOfOneSub t t⁻¹ w = 1-a+d*b-d := by
    rw [standardBurauDeterminantOfOneSub, standardBurauCharacteristicValue_reciprocal t ht hne]
    change (1 : Rat)^3-a*1^2+(d*b)*1-d = 1-a+d*b-d
    grind
  change (s+1)*standardBurauDeterminantOfOneSub t t⁻¹ w = _
  rw [determinant]
  have scaled := congrArg (d*·) hInv
  grind

private theorem negative_zpow_factor (t : Rat) (n : Int) : (-t)^n = (-1 : Rat)^n*t^n := by
  have natural (m : Nat) : (-t)^m = (-1 : Rat)^m*t^m := by
    rw [show -t = (-1)*t by grind, CommSemiring.mul_pow]
  cases n with
  | ofNat m => exact natural m
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1 : Nat) : Int) by omega]
    simp only [Rat.zpow_neg, Rat.zpow_natCast]
    rw [natural, Rat.inv_mul_rev, Rat.mul_comm]

private theorem inverse_zpow (t : Rat) (n : Int) : (t⁻¹)^n = t^(-n) := by
  cases n with
  | ofNat m =>
    change (t⁻¹)^((m : Nat) : Int) = t^(-((m : Nat) : Int))
    rw [Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast, Field.inv_pow]
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1 : Nat) : Int) by omega]
    simp only [Rat.zpow_neg, Int.neg_neg, Rat.zpow_natCast, ← Field.inv_pow, Rat.inv_inv]

private theorem oddWrithe_of_knot (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) : writhe w % 2 = 1 := by
  have h := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at h
  rw [length_eq_crossingCounts] at h
  rw [writhe_eq_crossingCounts]
  omega

private theorem negative_zpow_knot (t : Rat) (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) :
    (-t)^writhe w = -t^writhe w := by
  have odd := oddWrithe_of_knot w knot
  have minusOne : (-1 : Rat)^writhe w = -1 := by
    rw [show writhe w = 2*(writhe w/2)+1 by omega, Rat.zpow_add (by decide : (-1 : Rat) ≠ 0),
      minusOne_evenExponent, Rat.zpow_one, Rat.one_mul]
  rw [negative_zpow_factor, minusOne]
  grind

/-- The determinant identity with the odd writhe of a knot made explicit. -/
theorem unitJones_burauDeterminant_odd_writhe (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let s := t+t⁻¹
    let k := (writhe w+1)/2
    (s+1)*standardBurauDeterminantOfOneSub t t⁻¹ w =
      s*(s+2)*(1+t^writhe w)-(1+t)*(t^(-k)+t^(writhe w+k-1)) := by
  let k := (writhe w+1)/2
  have h := unitJones_standardBurauDeterminantOfOneSub t ht hne w knot unit
  dsimp only at h
  rw [negative_zpow_knot t w knot, inverse_zpow, Int.neg_neg] at h
  have factor : t^(writhe w+k-1) = t^writhe w*t^k*t⁻¹ := by
    rw [Int.sub_eq_add_neg, Rat.zpow_add ht, Rat.zpow_add ht, Field.zpow_neg_one]
  have inv : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  dsimp only
  rw [factor]
  grind

/-- The exact determinant condition at the positive Burau parameter four. -/
theorem unitJones_burauDeterminant_atFour (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let k := (writhe w+1)/2
    (21/4 : Rat)*standardBurauDeterminantOfOneSub 4 (1/4) w =
      (425/16)*(1+(4 : Rat)^writhe w)-5*((4 : Rat)^(-k)+(4 : Rat)^(writhe w+k-1)) := by
  have h := unitJones_burauDeterminant_odd_writhe 4 (by decide) (by decide) w knot unit
  dsimp only at h
  rw [show (4 : Rat)+4⁻¹+1 = 21/4 by decide +kernel,
    show ((4 : Rat)+4⁻¹)*((4 : Rat)+4⁻¹+2) = 425/16 by decide +kernel,
    show (4 : Rat)⁻¹ = 1/4 by decide +kernel, show (1+4 : Rat) = 5 by decide +kernel] at h
  exact h

private theorem four_nat_pow_ge_one (n : Nat) : (1 : Rat) ≤ (4 : Rat)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Rat.pow_succ]; grind

private theorem four_zpow_mono {a b : Int} (bound : a ≤ b) : (4 : Rat)^a ≤ (4 : Rat)^b := by
  have length : (↑(b-a).toNat : Int) = b-a := Int.toNat_of_nonneg (by omega)
  have big := four_nat_pow_ge_one (b-a).toNat
  have value : (4 : Rat)^(b-a) = (4 : Rat)^(b-a).toNat := by
    calc
      (4 : Rat)^(b-a) = (4 : Rat)^(↑(b-a).toNat : Int) := congrArg (fun n : Int => (4 : Rat)^n) length.symm
      _ = (4 : Rat)^(b-a).toNat := Rat.zpow_natCast _ _
  rw [← value] at big
  have hb : (4 : Rat)^b = (4 : Rat)^a*(4 : Rat)^(b-a) := by
    rw [← Rat.zpow_add (by decide : (4 : Rat) ≠ 0), show a+(b-a) = b by omega]
  have ha : 0 < (4 : Rat)^a := Rat.zpow_pos (by decide)
  rw [hb]
  have product := Rat.mul_nonneg (show 0 ≤ (4 : Rat)^a by grind)
    (show 0 ≤ (4 : Rat)^(b-a) - 1 by grind)
  grind

/-- At parameter four, a unit-Jones four-strand knot with writhe outside
`[-3,3]` has negative determinant of identity minus the Burau matrix. -/
theorem unitJones_burauDeterminant_atFour_negative_of_large_writhe
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (large : 3 < writhe w ∨ writhe w < -3) :
    standardBurauDeterminantOfOneSub 4 (1/4) w < 0 := by
  let r := writhe w
  let k := (r+1)/2
  let det := standardBurauDeterminantOfOneSub 4 (1/4) w
  have equation := unitJones_burauDeterminant_atFour w knot unit
  have parity : r % 2 = 1 := oddWrithe_of_knot w knot
  change (21/4 : Rat)*det = (425/16)*(1+(4 : Rat)^r)-
    5*((4 : Rat)^(-k)+(4 : Rat)^(r+k-1)) at equation
  have aPos : 0 < (4 : Rat)^(-k) := Rat.zpow_pos (by decide)
  have bPos : 0 < (4 : Rat)^(r+k-1) := Rat.zpow_pos (by decide)
  change 3 < r ∨ r < -3 at large
  change det < 0
  rcases large with above | below
  · have one : 1 ≤ (4 : Rat)^r := by
      simpa only [Rat.zpow_zero] using four_zpow_mono (show 0 ≤ r by omega)
    have big : (16 : Rat) ≤ (4 : Rat)^(k-1) := by
      simpa only [show (4 : Rat)^(2 : Int) = 16 by decide +kernel] using
        four_zpow_mono (show 2 ≤ k-1 by dsimp [k]; omega)
    have factor : (4 : Rat)^(r+k-1) = (4 : Rat)^(k-1)*(4 : Rat)^r := by
      rw [← Rat.zpow_add (by decide : (4 : Rat) ≠ 0), show k-1+r = r+k-1 by omega]
    have multiplied := Rat.mul_nonneg (show 0 ≤ (4 : Rat)^(k-1)-16 by grind)
      (show 0 ≤ (4 : Rat)^r by grind)
    rw [factor] at equation
    grind
  · have one : (4 : Rat)^r ≤ 1 := by
      simpa only [Rat.zpow_zero] using four_zpow_mono (show r ≤ 0 by omega)
    have big : (16 : Rat) ≤ (4 : Rat)^(-k) := by
      simpa only [show (4 : Rat)^(2 : Int) = 16 by decide +kernel] using
        four_zpow_mono (show 2 ≤ -k by dsimp [k]; omega)
    grind

/-- The four small odd writhes give the normalized unknot determinant at
parameter four for a unit-Jones four-strand knot. -/
theorem unitJones_burauDeterminant_atFour_of_small_writhe
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (low : -3 ≤ writhe w) (high : writhe w ≤ 3) :
    standardBurauDeterminantOfOneSub 4 (1/4) w = 85*(4 : Rat)^((writhe w-3)/2) := by
  have parity := oddWrithe_of_knot w knot
  have possible : writhe w = -3 ∨ writhe w = -1 ∨ writhe w = 1 ∨ writhe w = 3 := by omega
  have identity (r : Int) (occurs : r = -3 ∨ r = -1 ∨ r = 1 ∨ r = 3) :
      (425/16 : Rat)*(1+(4 : Rat)^r)-5*((4 : Rat)^(-((r+1)/2))+(4 : Rat)^(r+(r+1)/2-1)) =
        (21/4)*(85*(4 : Rat)^((r-3)/2)) := by
    rcases occurs with rfl | rfl | rfl | rfl <;> decide +kernel
  have equation := unitJones_burauDeterminant_atFour w knot unit
  dsimp only at equation
  rw [identity _ possible] at equation
  grind

/-- For unit-Jones four-strand knots, positivity of the standard Burau
determinant of identity minus the action at four is equivalent to the
writhe lying in `[-3,3]`. -/
theorem unitJones_burauDeterminant_atFour_pos_iff_small_writhe
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    0 < standardBurauDeterminantOfOneSub 4 (1/4) w ↔ -3 ≤ writhe w ∧ writhe w ≤ 3 := by
  constructor
  · intro positive
    constructor
    · by_cases inside : -3 ≤ writhe w
      · exact inside
      · have h := unitJones_burauDeterminant_atFour_negative_of_large_writhe w knot unit (.inr (by omega))
        grind
    · by_cases inside : writhe w ≤ 3
      · exact inside
      · have h := unitJones_burauDeterminant_atFour_negative_of_large_writhe w knot unit (.inl (by omega))
        grind
  · rintro ⟨low, high⟩
    rw [unitJones_burauDeterminant_atFour_of_small_writhe w knot unit low high]
    exact Rat.mul_pos (by decide) (Rat.zpow_pos (by decide))

private theorem weight_nonzero (t : Rat) (ht : t ≠ 0) : t+t⁻¹+1 ≠ 0 := by
  have inv : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have square := OrderedRing.sq_nonneg (a := 2*t+1)
  intro zero
  have scaled := congrArg (t*·) zero
  grind

private theorem small_writhe_identity (t : Rat) (ht : t ≠ 0) (r : Int)
    (small : r = -3 ∨ r = -1 ∨ r = 1 ∨ r = 3) :
    let s := t+t⁻¹
    let k := (r+1)/2
    s*(s+2)*(1+t^r)-(1+t)*(t^(-k)+t^(r+k-1)) =
      (s+1)*((1+t)*(1+t*t)*t^((r-3)/2)) := by
  have inv : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have invPow (n : Nat) : t^(-((n : Nat) : Int)) = (t⁻¹)^n := by
    rw [Rat.zpow_neg, Rat.zpow_natCast, Field.inv_pow]
  have i1 : t^(-1 : Int) = t⁻¹ := Field.zpow_neg_one t
  have i2 : t^(-2 : Int) = t⁻¹*t⁻¹ := by simpa [Rat.pow_succ] using invPow 2
  have i3 : t^(-3 : Int) = t⁻¹*t⁻¹*t⁻¹ := by simpa [Rat.pow_succ] using invPow 3
  have i5 : t^(-5 : Int) = t⁻¹*t⁻¹*t⁻¹*t⁻¹*t⁻¹ := by simpa [Rat.pow_succ] using invPow 5
  have p3 : t^(3 : Int) = t*t*t := by
    simpa [Rat.pow_succ] using (Rat.zpow_natCast t 3)
  have p4 : t^(4 : Int) = t*t*t*t := by
    simpa [Rat.pow_succ] using (Rat.zpow_natCast t 4)
  rcases small with rfl | rfl | rfl | rfl <;>
    simp [Int.reduceNeg, Int.reduceAdd, Int.reduceDiv, Int.reduceSub, i1, i2, i3, i5, p3, p4] <;> grind

/-- At every regular rational parameter, the four small odd writhes give
the determinant `(1+t)(1+t²) t^((w-3)/2)` for a four-strand unit-Jones knot. -/
theorem unitJones_burauDeterminant_of_small_writhe (t : Rat) (ht : t ≠ 0) (hne : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (low : -3 ≤ writhe w) (high : writhe w ≤ 3) :
    standardBurauDeterminantOfOneSub t t⁻¹ w = (1+t)*(1+t*t)*t^((writhe w-3)/2) := by
  have parity := oddWrithe_of_knot w knot
  have possible : writhe w = -3 ∨ writhe w = -1 ∨ writhe w = 1 ∨ writhe w = 3 := by omega
  have equation := unitJones_burauDeterminant_odd_writhe t ht hne w knot unit
  dsimp only at equation
  rw [small_writhe_identity t ht _ possible] at equation
  have nonzero := weight_nonzero t ht
  grind

/-- The normalized unknot determinant at all regular rational parameters
holds for a unit-Jones four-strand knot exactly at the four small odd writhes. -/
theorem unitJones_burauDeterminant_unknot_formula_iff_small_writhe
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    (∀ t : Rat, t ≠ 0 → t ≠ -1 →
      standardBurauDeterminantOfOneSub t t⁻¹ w = (1+t)*(1+t*t)*t^((writhe w-3)/2)) ↔
      -3 ≤ writhe w ∧ writhe w ≤ 3 := by
  constructor
  · intro equality
    apply (unitJones_burauDeterminant_atFour_pos_iff_small_writhe w knot unit).mp
    have four_eq := equality 4 (by decide) (by decide)
    rw [show (4 : Rat)⁻¹ = 1/4 by decide +kernel,
      show (1+4 : Rat)*(1+4*4) = 85 by decide +kernel] at four_eq
    rw [four_eq]
    exact Rat.mul_pos (by decide) (Rat.zpow_pos (by decide))
  · rintro ⟨low, high⟩ t ht regular
    exact unitJones_burauDeterminant_of_small_writhe t ht regular w knot unit low high

end Jones.TL₄
