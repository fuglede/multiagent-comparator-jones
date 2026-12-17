import ArborescentTopology.ReadSwing

/-!
# The two negative crossings in the original coordinates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Roof

theorem root {q : ℝ} (h : (atTime q false).1 = (atTime q true).1) :
    q = -(2/3) ∨ q = 2/3 := by
  simp only [atTime,sign,ite_false,ite_true,Bool.false_eq_true,bend,abs_eq_max_neg,min_def,max_def] at h
  grind

theorem first : Swing track (-1) 0 true false := by
  refine ⟨le_rfl,by norm_num,by norm_num,?_,?_,?_⟩
  · intro t h
    change (atTime (axisTime t) false).1 < (atTime (axisTime t) true).1
    norm_num [h,atTime,bend,sign]
  · intro t h
    change (atTime (axisTime t) true).1 < (atTime (axisTime t) false).1
    norm_num [h,atTime,bend,sign]
  intro t _ u e
  have v : axisTime t = -(2/3) := (root (q := axisTime t) e).resolve_right (by linarith)
  change (atTime (axisTime t) true).2 < (atTime (axisTime t) false).2
  norm_num [v,atTime,ridge,sign]

theorem second : Swing track 0 1 false true := by
  refine ⟨by norm_num,by norm_num,le_rfl,first.right,?_,?_⟩
  · intro t h
    change (atTime (axisTime t) false).1 < (atTime (axisTime t) true).1
    norm_num [h,atTime,bend,sign]
  intro t l _ e
  have v : axisTime t = 2/3 := (root (q := axisTime t) e).resolve_left (by linarith)
  change (atTime (axisTime t) false).2 < (atTime (axisTime t) true).2
  norm_num [v,atTime,ridge,sign]

theorem ends : track 0 = pins true ∧ track 1 = pins true := by
  constructor <;> funext j <;> norm_num [track,atTime,bend,sign,ridge,pins]

theorem read : openClass (openBraid track) = openClass (crossing true) * openClass (crossing true) := by
  have k := (first.two true moving).mul (second.two true moving)
  exact Span.full (by rw [ends.1,ends.2];exact k)
    (by intro i;rw [ends.1];rfl) (by intro i;rw [ends.2];rfl)

end Roof

end Jones.Arborescent.Pillow.Geometry.Weave
