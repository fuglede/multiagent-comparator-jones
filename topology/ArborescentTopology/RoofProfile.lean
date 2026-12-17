import ArborescentTopology.WingMatch

/-!
# Two negative interchanges in the remaining ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Roof

def bend (x : ℝ) := max (3*x-2) (min (2*x-1) (x-2/3))
def ridge (x : ℝ) := max 0 (min (x-1/3) (1-x))

def atTime (q : ℝ) (k : Bool) : Plane :=
  (sign k*bend |q|,sign k*(ridge q-ridge (-q)))

def track (t : I) := atTime (2*(t:ℝ)-1)

theorem moving : Moving track := by
  intro i
  unfold track atTime bend ridge
  fun_prop

theorem center {q : ℝ} (h : |q| ≤ 1/3) (k) : atTime q k = (sign k*(2*|q|-1),0) := by
  have b : bend |q| = 2*|q|-1 := by unfold bend;simp only [max_def,min_def];grind [abs_nonneg q]
  have r (y : ℝ) (e : y ≤ 1/3) : ridge y = 0 :=
    max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr e))
  rw [atTime,b,r _ (abs_le.mp h).2,r _ (by linarith [(abs_le.mp h).1]),sub_self,mul_zero]

theorem outside {q : ℝ} (h : 1/3 ≤ q) (i k) :
    atTime (sign i*q) k = (sign k*bend q,sign k*(sign i*ridge q)) := by
  have r : ridge (-q) = 0 :=
    max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr (by linarith)))
  rw [atTime,abs_mul,Wing.signs,one_mul,abs_of_nonneg (by linarith : 0 ≤ q)]
  cases i <;> simp [sign,r]

def size (x : ℝ) := 3/2-|x|+x

def time (x : ℝ) := (1-|x|) / size x

variable {x : ℝ}

theorem size_pos (a : x ∈ Center) : 0 < size x := by
  unfold size
  linarith [a.1,abs_le.mpr a]

theorem rate (a : x ∈ Center) :
    1/3 ≤ time x ∧ time x ≤ 1 ∧ bend (time x) = -x / size x ∧
      ridge (time x) = (1/2-|x|)/size x := by
  have k := size_pos a
  have l := a.1
  have u := a.2
  have t := abs_le.mpr a
  have h : 1/3 ≤ time x := (le_div_iff₀ k).mpr (by unfold size;linarith)
  have w : time x ≤ 1 := (div_le_one k).mpr (by unfold size;linarith)
  refine ⟨h,w,?_,?_⟩
  · have j : bend (time x) = max (3*time x-2) (time x-2/3) := by
      rw [bend,min_eq_right (by linarith : time x-2/3 ≤ 2*time x-1)]
    rw [j,eq_comm,← mul_left_inj' k.ne',div_mul_cancel₀ _ k.ne',max_mul_of_nonneg _ _ k.le]
    simp only [sub_mul,mul_assoc,time,div_mul_cancel₀ _ k.ne']
    unfold size
    rw [abs_eq_max_neg,max_def,max_def]
    split_ifs <;> linarith
  rw [ridge,max_eq_right (le_min (by linarith) (by linarith)),← mul_left_inj' k.ne',
    div_mul_cancel₀ _ k.ne',min_mul_of_nonneg _ _ k.le]
  simp only [sub_mul,time,div_mul_cancel₀ _ k.ne']
  unfold size
  rw [abs_eq_max_neg,min_def,max_def]
  split_ifs <;> linarith

end Roof

end Jones.Arborescent.Pillow.Geometry.Weave
