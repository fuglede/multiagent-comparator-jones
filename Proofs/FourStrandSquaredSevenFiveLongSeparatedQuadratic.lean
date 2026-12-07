import Proofs.FourStrandSquaredSevenEliminantSigns

/-! Quadratic and discriminant for equal first and third single squares. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind IntegerSignPolynomial

/-- Leading coefficient after the area equation eliminates the second exponent. -/
def fiveLongSeparatedSlope [Mul K] [Add K] [Sub K] (k : Int → K) (e f z : K) : K :=
  k 12*e*f+k 30-k 12*z

/-- Constant coefficient of the area-reduced quadratic. -/
def fiveLongSeparatedConstant [Mul K] [Add K] [Sub K] (k : Int → K) (e f z : K) : K :=
  let x := e+k 2
  x*f*(f-k 1)*(x-k 1)*(k 4*e*f+k 4*x+k 7-k 6*z)

/-- With the two single-square exponents normalized to one, the
second derivative is quadratic in the fourth exponent. -/
theorem fiveLongSeparated_quadratic (e d f z : Int) :
    let x := e+2
    let h := x*f
    forwardSevenSecondCore id 1 (-(2*d+h)) 1 d x f z =
      fiveLongSeparatedSlope id e f z*d*(d+h-1)+fiveLongSeparatedConstant id e f z := by
  simp only [forwardSevenSecondCore,fiveLongSeparatedSlope,fiveLongSeparatedConstant,id_eq]
  grind only

private def margin [Mul K] [Add K] [Sub K] (k : Int → K) (e f z : K) : K :=
  let shift := (e+k 2)*f-k 1
  k 4*fiveLongSeparatedConstant k e f z-fiveLongSeparatedSlope k e f z*shift*shift

private theorem no_root (e d f z : Int)
    (root : fiveLongSeparatedSlope id e f z*d*(d+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0)
    (exclusion : 0 < fiveLongSeparatedSlope id e f z*margin id e f z) : False := by
  let A := fiveLongSeparatedSlope id e f z
  let C := fiveLongSeparatedConstant id e f z
  let h := (e+2)*f-1
  let t := 2*d+h
  have asQuad : A*d*(d+h)+C = 0 := by
    change A*d*(d+(e+2)*f-1)+C = 0 at root
    simpa only [h,Int.add_sub_assoc] using root
  have completed : A*A*(t*t)+A*margin id e f z = 0 := by
    calc
      _ = 4*A*(A*d*(d+h)+C) := by
        change A*A*((2*d+h)*(2*d+h))+A*(4*C-A*h*h)=_
        grind only
      _ = 0 := by simp [asQuad]
  have squares : 0 ≤ A*A*(t*t) :=
    Int.mul_nonneg (by simpa [Int.pow_succ] using Int.sq_nonneg A)
      (by simpa [Int.pow_succ] using Int.sq_nonneg t)
  change 0 < A*margin id e f z at exclusion
  omega

private def ray (base : Int) (index : Nat) : IntegerSignPolynomial :=
  if base < 0 then const base-var index else const base+var index

private def distance (base value : Int) : Int :=
  if base < 0 then base-value else value-base

private def onRay (base value : Int) : Prop :=
  if base < 0 then value ≤ base else base ≤ value

private theorem distance_nonneg (base value : Int) (bound : onRay base value) :
    0 ≤ distance base value := by
  unfold onRay at bound
  unfold distance
  split <;> simp_all <;> omega

private theorem ray_eval (u : Nat → Int) (base value : Int) (index : Nat)
    (atIndex : u index = distance base value) : (ray base index).eval u = value := by
  by_cases negative : base < 0 <;> simp [ray,distance,negative,atIndex] <;> omega

private def rayMargin (e f z : Int) : IntegerSignPolynomial :=
  margin const (ray e 0) (ray f 1) (const z)

private theorem margin_sign_on_rays (e₀ f₀ e f z : Int)
    (eBound : onRay e₀ e) (fBound : onRay f₀ f) :
    ((rayMargin e₀ f₀ z).positive = true → 0 < margin id e f z) ∧
      ((-rayMargin e₀ f₀ z).positive = true → margin id e f z < 0) := by
  let u := fun i : Nat => if i = 0 then distance e₀ e else distance f₀ f
  have nonneg (i : Nat) : 0 ≤ u i := by
    unfold u
    split
    · exact distance_nonneg _ _ eBound
    · exact distance_nonneg _ _ fBound
  have evalE := ray_eval u e₀ e 0 rfl
  have evalF := ray_eval u f₀ f 1 rfl
  have value : (rayMargin e₀ f₀ z).eval u = margin id e f z := by
    simp only [rayMargin,margin,fiveLongSeparatedSlope,fiveLongSeparatedConstant,
      eval_add,eval_sub,eval_mul,eval_const,evalE,evalF,id_eq]
  constructor
  · intro sign
    exact value ▸ eval_pos_of_positive u nonneg _ sign
  · intro sign
    have result := eval_pos_of_positive u nonneg _ sign
    rw [eval_neg,value] at result
    omega

set_option maxHeartbeats 600000 in
private theorem margin_positive_checked (z : Int) (difference : z = 0 ∨ z = 1) :
    (rayMargin (-3) (-3) z).positive = true ∧ (rayMargin 3 3 z).positive = true := by
  rcases difference with rfl | rfl <;> decide +kernel

set_option maxHeartbeats 700000 in
private theorem margin_negative_checked (z : Int) (difference : z = 0 ∨ z = 1) :
    (-rayMargin (-3) 3 z).positive = true ∧
    (-rayMargin 16 (-3) z).positive = true ∧
    (-rayMargin 3 (-16) z).positive = true := by
  rcases difference with rfl | rfl <;> decide +kernel

private theorem positive_product_large (e f : Int) (he : 3 ≤ e) (hf : 3 ≤ f) :
    9 ≤ e*f := by
  calc
    9 ≤ e*3 := by omega
    _ ≤ e*f := Int.mul_le_mul_of_nonneg_left hf (by omega)

private theorem negative_product_large (e f : Int) (he : 3 ≤ e) (hf : f ≤ -3) :
    e*f ≤ -9 := by
  calc
    e*f ≤ e*(-3) := Int.mul_le_mul_of_nonneg_left hf (by omega)
    _ ≤ -9 := by omega

private theorem positive_slope (e f z : Int) (product : 9 ≤ e*f) (difference : z = 0 ∨ z = 1) :
    0 < fiveLongSeparatedSlope id e f z := by
  simp only [fiveLongSeparatedSlope,id_eq,Int.mul_assoc]
  omega

private theorem negative_slope (e f z : Int) (product : e*f ≤ -9) (difference : z = 0 ∨ z = 1) :
    fiveLongSeparatedSlope id e f z < 0 := by
  simp only [fiveLongSeparatedSlope,id_eq,Int.mul_assoc]
  omega

theorem fiveLongSeparatedSlope_negative (e f z : Int) (he : 3 ≤ e) (hf : f ≤ -3)
    (difference : z = 0 ∨ z = 1) : fiveLongSeparatedSlope id e f z < 0 :=
  negative_slope e f z (negative_product_large e f he hf) difference

/-- Every integer root with two longer free exponents lies in the small
mixed-sign rectangle. Outside it the quadratic has negative discriminant. -/
theorem fiveLongSeparated_root_bounded (e d f z : Int)
    (eLong : e ≤ -3 ∨ 3 ≤ e) (fLong : f ≤ -3 ∨ 3 ≤ f) (difference : z = 0 ∨ z = 1)
    (root : fiveLongSeparatedSlope id e f z*d*(d+(e+2)*f-1)+fiveLongSeparatedConstant id e f z = 0) :
    3 ≤ e ∧ e < 16 ∧ -16 < f ∧ f ≤ -3 := by
  have up := margin_positive_checked z difference
  have down := margin_negative_checked z difference
  rcases eLong with eNeg | ePos
  · rcases fLong with fNeg | fPos
    · have product : 9 ≤ e*f := by
        have result := positive_product_large (-e) (-f) (by omega) (by omega)
        simpa [Int.neg_mul_neg] using result
      have strictMargin := (margin_sign_on_rays (-3) (-3) e f z
        (by simpa [onRay] using eNeg) (by simpa [onRay] using fNeg)).1 up.1
      exact False.elim (no_root e d f z root (Int.mul_pos (positive_slope e f z product difference) strictMargin))
    · have product : e*f ≤ -9 := by
        rw [Int.mul_comm]
        exact negative_product_large f e fPos eNeg
      have strictMargin := (margin_sign_on_rays (-3) 3 e f z
        (by simpa [onRay] using eNeg) (by simpa [onRay] using fPos)).2 down.1
      exact False.elim (no_root e d f z root (Int.mul_pos_of_neg_of_neg
        (negative_slope e f z product difference) strictMargin))
  · rcases fLong with fNeg | fPos
    · have leading := negative_slope e f z (negative_product_large e f ePos fNeg) difference
      have eBound : e < 16 := by
        by_cases small : e < 16
        · exact small
        · have strictMargin := (margin_sign_on_rays 16 (-3) e f z
            (by unfold onRay; simp; omega) (by simpa [onRay] using fNeg)).2 down.2.1
          exact False.elim (no_root e d f z root (Int.mul_pos_of_neg_of_neg leading strictMargin))
      have fBound : -16 < f := by
        by_cases small : -16 < f
        · exact small
        · have strictMargin := (margin_sign_on_rays 3 (-16) e f z
            (by simpa [onRay] using ePos) (by unfold onRay; simp; omega)).2 down.2.2
          exact False.elim (no_root e d f z root (Int.mul_pos_of_neg_of_neg leading strictMargin))
      exact ⟨ePos,eBound,fBound,fNeg⟩
    · have leading := positive_slope e f z (positive_product_large e f ePos fPos) difference
      have strictMargin := (margin_sign_on_rays 3 3 e f z
        (by simpa [onRay] using ePos) (by simpa [onRay] using fPos)).1 up.2
      exact False.elim (no_root e d f z root (Int.mul_pos leading strictMargin))

end Jones.TL₄.FoldKernelTransfer
