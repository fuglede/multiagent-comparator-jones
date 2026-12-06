import Proofs.RationalBilinearBounds

/-!
# Dyadic interval certificates for trilinear evaluations

The eight corners of a box bound a function that is affine in each
of its three arguments.
-/

namespace Jones.RationalTrilinear

open Lean.Grind
open RationalBilinear (Interval)

structure Coefficients where
  constant : RationalBilinear.Coefficients
  slope : RationalBilinear.Coefficients
  deriving DecidableEq

def Coefficients.value (p : Coefficients) (x y z : Rat) : Rat :=
  p.constant.value y z + x*p.slope.value y z

private def Coefficients.slice (p : Coefficients) (x : Rat) : RationalBilinear.Coefficients :=
  ⟨p.constant.constant + x*p.slope.constant, p.constant.left + x*p.slope.left,
    p.constant.right + x*p.slope.right, p.constant.mixed + x*p.slope.mixed⟩

private theorem Coefficients.slice_value (p : Coefficients) (x y z : Rat) :
    (p.slice x).value y z = p.value x y z := by
  simp only [Coefficients.slice, Coefficients.value, RationalBilinear.Coefficients.value]
  grind

theorem box_between (p : Coefficients) (s lo hi x y z : Rat) (xb yb zb : Interval)
    (insideX : xb.lower ≤ x ∧ x ≤ xb.upper) (insideY : yb.lower ≤ y ∧ y ≤ yb.upper)
    (insideZ : zb.lower ≤ z ∧ z ≤ zb.upper)
    (corners : ∀ a ∈ [xb.lower,xb.upper], ∀ b ∈ [yb.lower,yb.upper], ∀ c ∈ [zb.lower,zb.upper],
      lo < s*p.value a b c ∧ s*p.value a b c < hi) : lo < s*p.value x y z ∧ s*p.value x y z < hi := by
  have alongYZ (a : Rat) (mem : a ∈ [xb.lower,xb.upper]) : lo < s*p.value a y z ∧ s*p.value a y z < hi := by
    have sliceCorners (b : Rat) (hb : b ∈ [yb.lower,yb.upper]) (c : Rat) (hc : c ∈ [zb.lower,zb.upper]) :
        lo < s*(p.slice a).value b c ∧ s*(p.slice a).value b c < hi := by
      simpa only [Coefficients.slice_value] using corners a mem b hb c hc
    simpa only [Coefficients.slice_value] using
      RationalBilinear.rectangle_between (p.slice a) s lo hi y z yb zb insideY insideZ sliceCorners
  exact RationalBilinear.affine_between (fun t => s*p.value t y z) (s*p.constant.value y z) (s*p.slope.value y z)
    x xb.lower xb.upper lo hi (fun t => by unfold Coefficients.value; grind) insideX
    (alongYZ xb.lower (by simp)) (alongYZ xb.upper (by simp))

/-- Check the eight corners against a common signed dyadic octave. -/
def checkBox (p : Coefficients) (xb yb zb : Interval) : Bool :=
  let anchor := p.value xb.lower yb.lower zb.lower
  let exponent := RationalBilinear.lowerExponent anchor
  let sign : Rat := if anchor < 0 then -1 else 1
  [xb.lower,xb.upper].all fun x => [yb.lower,yb.upper].all fun y => [zb.lower,zb.upper].all fun z =>
    decide ((2 : Rat)^exponent < sign*p.value x y z ∧ sign*p.value x y z < (2 : Rat)^(exponent+1))

theorem checkBox_sound (p : Coefficients) (xb yb zb : Interval) (x y z : Rat)
    (insideX : xb.lower ≤ x ∧ x ≤ xb.upper) (insideY : yb.lower ≤ y ∧ y ≤ yb.upper)
    (insideZ : zb.lower ≤ z ∧ z ≤ zb.upper) (checked : checkBox p xb yb zb = true) :
    ∃ k : Int, (2 : Rat)^k < p.value x y z ∧ p.value x y z < (2 : Rat)^(k+1) ∨
      (2 : Rat)^k < -p.value x y z ∧ -p.value x y z < (2 : Rat)^(k+1) := by
  let anchor := p.value xb.lower yb.lower zb.lower
  let k := RationalBilinear.lowerExponent anchor
  let s : Rat := if anchor < 0 then -1 else 1
  change [xb.lower,xb.upper].all (fun a => [yb.lower,yb.upper].all fun b => [zb.lower,zb.upper].all fun c =>
    decide ((2 : Rat)^k < s*p.value a b c ∧ s*p.value a b c < (2 : Rat)^(k+1))) = true at checked
  have corners (a : Rat) (ha : a ∈ [xb.lower,xb.upper]) (b : Rat) (hb : b ∈ [yb.lower,yb.upper])
      (c : Rat) (hc : c ∈ [zb.lower,zb.upper]) : (2 : Rat)^k < s*p.value a b c ∧ s*p.value a b c < (2 : Rat)^(k+1) :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb) c hc)
  have result := box_between p s ((2 : Rat)^k) ((2 : Rat)^(k+1)) x y z xb yb zb insideX insideY insideZ corners
  refine ⟨k,?_⟩
  by_cases neg : anchor < 0
  · right
    have sign : s = -1 := ite_eq_left neg
    rw [sign] at result
    grind
  · left
    have sign : s = 1 := ite_eq_right neg
    simpa only [sign, Rat.one_mul] using result

end Jones.RationalTrilinear
