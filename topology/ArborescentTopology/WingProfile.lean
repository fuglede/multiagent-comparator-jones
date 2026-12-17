import ArborescentTopology.BoxRays

/-!
# Piecewise linear paths for the three- and five-crossing boxes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

def wave (i : Bool) (x : ℝ) :=
  max (-x) (if i then min ((1-5*x)/3) (max (-x) (x-1/10)) else min x ((1-10*x)/8))

def offset (i : Bool) (x : ℝ) := if 0 ≤ x then wave i x else -wave i (-x)

def height (i : Bool) (x : ℝ) :=
  max 0 (1/2-|x|) * (|x|-1/20) * (if i then |x|-3/20 else 1)

theorem wave_zero (i) : wave i 0 = 0 := by cases i <;> norm_num [wave]

theorem wave_outer (i) {x : ℝ} (h : 1/2 ≤ x) : wave i x = -x := by
  cases i <;> simp only [wave,min_def,max_def,ite_false,ite_true,Bool.false_eq_true] <;> grind

theorem offset_outer (i) {x : ℝ} (h : 1/2 ≤ |x|) : offset i x = -x := by
  rw [offset]
  split
  next v => rw [abs_of_nonneg v] at h;exact wave_outer i h
  next v =>
    rw [abs_of_neg (not_le.mp v)] at h
    rw [wave_outer i h,neg_neg]

theorem offset_zero (i) : offset i 0 = 0 := by simp [offset,wave_zero]

theorem offset_neg (i) (x : ℝ) : offset i (-x) = -offset i x := by
  rcases lt_trichotomy 0 x with h|rfl|h
  · rw [offset,offset,ite_eq_right (by linarith),ite_eq_left h.le,neg_neg]
  · simp [offset_zero]
  rw [offset,offset,ite_eq_right (not_le.mpr h),ite_eq_left (by linarith),neg_neg]

theorem offset_cont (i) : Continuous (offset i) := by
  have v : Continuous (wave i) := by unfold wave;cases i <;> simp only [ite_false,
    ite_true,Bool.false_eq_true] <;> fun_prop
  exact v.if_le (v.comp continuous_id.neg).neg continuous_const continuous_id
    (by intro x h;change (0:ℝ) = x at h;subst x;simp [wave_zero])

theorem height_cont (i) : Continuous (height i) := by
  unfold height
  cases i <;> simp only [ite_false,ite_true,Bool.false_eq_true] <;> fun_prop

theorem height_outer (i) {x : ℝ} (h : 1/2 ≤ |x|) : height i x = 0 := by
  rw [height,max_eq_left (sub_nonpos.mpr h),zero_mul,zero_mul]

theorem height_neg (i) (x : ℝ) : height i (-x) = height i x := by simp [height]

theorem offset_bound (i) {x : ℝ} (h : |x| ≤ 1/2) : |offset i x| ≤ 1/2 := by
  have k (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1/2) : |wave i t| ≤ 1/2 := by
    cases i <;> rw [abs_le] <;>
      simp only [wave,min_def,max_def,ite_true,ite_false,Bool.false_eq_true] <;> grind
  unfold offset
  split
  next v => rw [abs_of_nonneg v] at h;exact k x v h
  next v =>
    rw [abs_neg]
    rw [abs_of_neg (not_le.mp v)] at h
    exact k _ (by linarith) h

def denom (i : Bool) (x : ℝ) := 2-|x|+2*min 0 (offset i x)

def clock (i : Bool) (x : ℝ) := x / denom i x

abbrev Domain := Set.Icc (-1:ℝ) (1/2)

theorem denom_pos (i) {x : ℝ} (h : x ∈ Domain) : 0 < denom i x := by
  rw [denom]
  rcases le_total |x| (1/2) with a|a
  · have := abs_le.mp (offset_bound i a)
    simp only [min_def]
    grind
  rw [offset_outer i a]
  have v := h.1
  have w := h.2
  simp only [abs_eq_max_neg,min_def,max_def]
  grind

theorem denom_cont (i) : Continuous (denom i) :=
  by unfold denom;have := offset_cont i;fun_prop

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
