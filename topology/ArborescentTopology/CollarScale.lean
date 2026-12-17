import ArborescentTopology.PlaneOpen

/-!
# Squeezing an open coordinate into a bounded interval while fixing a smaller one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

def narrow (r x : ℝ) := 2*r*(x/(r + max r |x|))

theorem narrow_cont (p : 0 < r) : Continuous (narrow r) := by
  have t (x : ℝ) : r + max r |x| ≠ 0 := by positivity
  unfold narrow
  fun_prop

theorem narrow_fix (p : 0 < r) (q : |x| ≤ r) : narrow r x = x := by
  rw [narrow,max_eq_left q,← two_mul]
  field_simp

theorem narrow_small (p : 0 < r) (x : ℝ) : |narrow r x| < 2*r := by
  rw [narrow,abs_mul,abs_of_pos (show 0 < 2*r by positivity),abs_div,
    abs_of_pos (show 0 < r + max r |x| by positivity)]
  exact mul_lt_of_lt_one_right (by positivity)
    ((div_lt_one (by positivity)).mpr ((le_max_right _ _).trans_lt (lt_add_of_pos_left _ p)))

theorem narrow_step (p : 0 < r) (t : x < y) (q : 0 ≤ x) :
    narrow r x < narrow r y := by
  have u := q.trans t.le
  rw [narrow,narrow,abs_of_nonneg q,abs_of_nonneg u]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),mul_add,mul_add]
  refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right t p) ?_
  rcases max_choice r y with e|e
  · rw [e]
    exact mul_le_mul t.le (le_max_left ..) p.le u
  rw [e,mul_comm x]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) u

theorem narrow_neg (r x) : narrow r (-x) = -narrow r x := by
  simp [narrow,neg_div]

theorem narrow_strict (p : 0 < r) : StrictMono (narrow r) := by
  intro x y l
  rcases le_total 0 x with q|q
  · exact narrow_step p l q
  rcases le_total y 0 with k|k
  · simpa only [narrow_neg,neg_lt_neg_iff] using
      narrow_step p (neg_lt_neg l) (neg_nonneg.mpr k)
  rcases q.eq_or_lt with rfl|a
  · exact narrow_step p l le_rfl
  rcases k.eq_or_lt with b|b
  · rw [← b]
    simpa only [narrow_neg,neg_lt_neg_iff] using
      narrow_step p (neg_lt_neg a) (neg_nonneg.mpr le_rfl)
  have h := narrow_step p (neg_lt_neg a) (neg_nonneg.mpr le_rfl)
  rw [narrow_neg,narrow_neg,neg_lt_neg_iff] at h
  exact h.trans (narrow_step p b le_rfl)

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
