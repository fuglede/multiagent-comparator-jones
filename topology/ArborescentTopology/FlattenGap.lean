import ArborescentTopology.FlattenLift

/-!
# A bounded correction for the stereographic denominator
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

def denom (x : Four) := Geometry.radius (dropHeight x) - x.2

theorem denom_cont : Continuous denom := by unfold denom Geometry.radius squares dropHeight;fun_prop

theorem denom_le {s t : ℝ} (u : Space) (k : s ≤ t) : denom (u,t) ≤ denom (u,s) := by
  let R (t : ℝ) := Geometry.radius (u.1,t)
  have f (t : ℝ) := Real.sq_sqrt (squares_nonneg (u.1,t))
  have g : (R t)^2 = u.1.1^2 + u.1.2^2 + t^2 := f t
  have j : (R s)^2 = u.1.1^2 + u.1.2^2 + s^2 := f s
  have h : 0 ≤ R s := Real.sqrt_nonneg _
  have b : s ≤ R s := by nlinarith [sq_nonneg u.1.1,sq_nonneg u.1.2]
  change R t - t ≤ R s - s
  have e : R t ≤ R s + (t-s) := by nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr b)]
  linarith

theorem denom_scale (k : 0 ≤ a) (x : Four) : denom (dilate a x) = a * denom x := by
  change Geometry.radius (times a (dropHeight x)) - a*x.2 = _
  rw [denom,Geometry.radius,Geometry.radius,Ball.squares_times,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq k,mul_sub]

def corr (a : ℝ) (x : Four) :=
  x.1.2^2 / (2 * max (denom x) (a * |x.1.2|))

theorem corr_scale (a : ℝ) (k : 0 ≤ b) (x : Four) :
    corr a (dilate b x) = b * corr a x := by
  rcases k.eq_or_lt with rfl|l
  · simp [corr,dilate_zero]
  rw [corr,denom_scale l.le,corr]
  simp only [dilate,times,abs_mul,abs_of_pos l]
  rw [mul_left_comm a b,← mul_max_of_nonneg _ _ l.le]
  rw [mul_left_comm 2 b, mul_pow, sq b,mul_assoc]
  rw [mul_div_mul_left _ _ l.ne',mul_div_assoc]

theorem denom_bound (h : 0 < a) {x : Four} (v : x.1.2 ≠ 0) :
    0 < 2 * max (denom x) (a * |x.1.2|) :=
  mul_pos _root_.two_pos (lt_max_of_lt_right (mul_pos h (abs_pos.mpr v)))

theorem corr_bound (h : 0 < a) (x : Four) :
    0 ≤ corr a x ∧ corr a x ≤ |x.1.2| / (2*a) := by
  by_cases k : x.1.2 = 0
  · simp [corr,k]
  refine ⟨div_nonneg (sq_nonneg _) (denom_bound h k).le,?_⟩
  have p := mul_pos _root_.two_pos (mul_pos h (abs_pos.mpr k))
  refine (div_le_div_of_nonneg_left (sq_nonneg _) p
    (mul_le_mul_of_nonneg_left (le_max_right _ _) _root_.two_pos.le)).trans_eq ?_
  rw [← sq_abs x.1.2]
  field_simp

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
