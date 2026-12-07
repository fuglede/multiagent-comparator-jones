import Proofs.SparseLaurentEvaluation

/-!
# Dyadic interval certificates for bilinear evaluations

Checking the four corners bounds an affine function in each of two
variables on the whole rectangle. The certificate checks that the
range lies between two consecutive signed powers of two.
-/

namespace Jones.RationalBilinear

open Lean.Grind

structure Coefficients where
  constant : Rat
  left : Rat
  right : Rat
  mixed : Rat
  deriving DecidableEq

def Coefficients.value (p : Coefficients) (x y : Rat) : Rat :=
  p.constant + p.left*x + p.right*y + p.mixed*x*y

structure Interval where
  lower : Rat
  upper : Rat

theorem affine_between (f : Rat → Rat) (b slope x x₀ x₁ lo hi : Rat)
    (form : ∀ t, f t = b+slope*t) (inside : x₀ ≤ x ∧ x ≤ x₁)
    (left : lo < f x₀ ∧ f x₀ < hi) (right : lo < f x₁ ∧ f x₁ < hi) :
    lo < f x ∧ f x < hi := by
  simp only [form] at left right ⊢
  by_cases slopePos : 0 ≤ slope
  · have lower := Rat.mul_le_mul_of_nonneg_left inside.1 slopePos
    have upper := Rat.mul_le_mul_of_nonneg_left inside.2 slopePos
    grind
  · have positiveNeg : 0 ≤ -slope := by grind
    have lower := Rat.mul_le_mul_of_nonneg_left inside.1 positiveNeg
    have upper := Rat.mul_le_mul_of_nonneg_left inside.2 positiveNeg
    grind

/-- Bounds on the four corners hold on the entire rectangle. -/
theorem rectangle_between (p : Coefficients) (s lo hi x y : Rat) (xb yb : Interval)
    (insideX : xb.lower ≤ x ∧ x ≤ xb.upper) (insideY : yb.lower ≤ y ∧ y ≤ yb.upper)
    (corners : ∀ a ∈ [xb.lower,xb.upper], ∀ b ∈ [yb.lower,yb.upper],
      lo < s*p.value a b ∧ s*p.value a b < hi) : lo < s*p.value x y ∧ s*p.value x y < hi := by
  have alongY (a : Rat) (mem : a ∈ [xb.lower,xb.upper]) : lo < s*p.value a y ∧ s*p.value a y < hi :=
    affine_between (fun t => s*p.value a t) (s*(p.constant+p.left*a)) (s*(p.right+p.mixed*a))
      y yb.lower yb.upper lo hi (fun t => by unfold Coefficients.value; grind) insideY
      (corners a mem yb.lower (by simp)) (corners a mem yb.upper (by simp))
  exact affine_between (fun t => s*p.value t y) (s*(p.constant+p.right*y)) (s*(p.left+p.mixed*y))
    x xb.lower xb.upper lo hi (fun t => by unfold Coefficients.value; grind) insideX
    (alongY xb.lower (by simp)) (alongY xb.upper (by simp))

private def magnitude (r : Rat) : Rat := if r < 0 then -r else r

/-- Choose the lower exponent of an octave containing the magnitude. -/
def lowerExponent (r : Rat) : Int :=
  let a := magnitude r
  let estimate := (a.num.natAbs.log2 : Int) - (a.den.log2 : Int)
  if a < (2 : Rat)^estimate then estimate-1 else estimate

/-- Check the corners against the signed dyadic interval suggested by
the lower corner. The interval bounds are checked directly. -/
def checkRectangle (p : Coefficients) (xb yb : Interval) : Bool :=
  let anchor := p.value xb.lower yb.lower
  let exponent := lowerExponent anchor
  let sign : Rat := if anchor < 0 then -1 else 1
  [xb.lower,xb.upper].all fun x => [yb.lower,yb.upper].all fun y =>
    decide ((2 : Rat)^exponent < sign*p.value x y ∧ sign*p.value x y < (2 : Rat)^(exponent+1))

/-- A successful rectangle certificate bounds the magnitude strictly
between consecutive powers of two. -/
theorem checkRectangle_sound (p : Coefficients) (xb yb : Interval) (x y : Rat)
    (insideX : xb.lower ≤ x ∧ x ≤ xb.upper) (insideY : yb.lower ≤ y ∧ y ≤ yb.upper)
    (checked : checkRectangle p xb yb = true) :
    ∃ k : Int, (2 : Rat)^k < p.value x y ∧ p.value x y < (2 : Rat)^(k+1) ∨
      (2 : Rat)^k < -p.value x y ∧ -p.value x y < (2 : Rat)^(k+1) := by
  let anchor := p.value xb.lower yb.lower
  let k := lowerExponent anchor
  let s : Rat := if anchor < 0 then -1 else 1
  change [xb.lower,xb.upper].all (fun a => [yb.lower,yb.upper].all fun b =>
    decide ((2 : Rat)^k < s*p.value a b ∧ s*p.value a b < (2 : Rat)^(k+1))) = true at checked
  have corners (a : Rat) (ha : a ∈ [xb.lower,xb.upper]) (b : Rat) (hb : b ∈ [yb.lower,yb.upper]) :
      (2 : Rat)^k < s*p.value a b ∧ s*p.value a b < (2 : Rat)^(k+1) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb)
  have result := rectangle_between p s ((2 : Rat)^k) ((2 : Rat)^(k+1)) x y xb yb insideX insideY corners
  refine ⟨k,?_⟩
  by_cases neg : anchor < 0
  · right
    have sign : s = -1 := ite_eq_left neg
    rw [sign] at result
    grind
  · left
    have sign : s = 1 := ite_eq_right neg
    simpa only [sign, Rat.one_mul] using result

end Jones.RationalBilinear
