import ArborescentTopology.BoardProjection

/-!
# An antipodal planar loop has no continuous argument lift
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace Sense

variable {F : Plane → Plane} {x y : Plane} {r : ℝ} {S : Set Plane}

theorem vector_half (z) : vector (z+phase 1) = -vector z := by
  rw [vector,Comparison.rim_opposite]
  rfl

theorem arg_opposite (h : x ≠ 0) : arg (-x) = arg x + phase 1 := by
  apply vector_inj
  rw [vector_half,arg_eq h,arg_eq (neg_ne_zero.mpr h)]
  ext <;> simp [unitVec,SumBall.norm,neg_div]

theorem half_ne_zero : phase 1 ≠ 0 := by
  intro t
  obtain ⟨k,h⟩ := phase_iff.mp (show phase 1 = phase 0 from t)
  have a : (0:ℤ) < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have b : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  omega

theorem half_twice (z : Angle) : z + phase 1 + phase 1 = z := by
  have t : phase 1 + phase 1 = 0 := (phase_iff (v:=1+1) (w:=0)).mpr ⟨1,by norm_num⟩
  rw [add_assoc,t,add_zero]

theorem antipodal {f : Angle → Plane} (t : ∀ z, f (z+phase 1) = - f z)
    (u : ∀ z, f z ≠ 0) : ¬ Log (arg ∘ f) := by
  rintro ⟨g,c,p⟩
  let d (z : Angle) := g (z+phase 1)-g z
  have a : Continuous d := (c.comp (continuous_id.add continuous_const)).sub c
  have h (z) : phase (d z) = phase 1 := by
    change phase (g (z+phase 1)) - phase (g z) = _
    rw [p,p,Function.comp_apply,Function.comp_apply,t,arg_opposite (u z),add_sub_cancel_left]
  have v : d = fun _ => d 0 := circle_cover.eq_of_comp_eq a continuous_const
    (funext fun z => (h z).trans (h 0).symm) 0 rfl
  have k := congrFun v (0+phase 1)
  change g (0+phase 1+phase 1)-g (0+phase 1) = g (0+phase 1)-g 0 at k
  rw [half_twice] at k
  have j : d 0 = 0 := by unfold d;linarith
  exact half_ne_zero ((h 0).symm.trans (congrArg phase j))

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
