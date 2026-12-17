import ArborescentTopology.AngleClass

/-!
# The two integral periods of an angular coordinate on a torus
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

open Winding

variable {a b d n m : ℤ} {w : Torus → Angle}

theorem real_step {g : Plane → ℝ} (p : Continuous g) (q : ∀ z, phase (g z) = w (wrap z))
    (v : Plane) (t : ∀ z, wrap (z+v) = wrap z) :
    ∃ n : ℤ, ∀ z, g (z+v) = g z + 2*n := by
  have e (z) : phase (g (z+v)) = phase (g z) := by rw [q,q,t]
  obtain ⟨n,k⟩ := phase_iff.mp (e 0)
  have f : (fun z => g (z+v)) = fun z => g z + 2*n :=
    circle_cover.eq_of_comp_eq (p.comp (continuous_id.add continuous_const))
      (p.add continuous_const) (funext fun z =>
        (e z).trans (phase_iff.mpr ⟨n,rfl⟩).symm) 0 k
  exact ⟨n,congrFun f⟩

theorem angle_factor {f : Plane → ℝ} (p : Continuous f)
    (a : Function.Periodic f (2,0)) (b : Function.Periodic f (0,2)) :
    ∃ g : Torus → ℝ, Continuous g ∧ ∀ z, g (wrap z) = f z := by
  refine Graph.factor wrap_quotient.isQuotientMap p ?_
  intro x y g
  obtain ⟨v,rfl⟩ := wrap_eq.mp g
  have e : period y v = y + v.q • ((2,0) : Plane) + v.p • ((0,2) : Plane) := by
    ext <;> simp [period,zsmul_eq_mul] <;> ring
  rw [e,b.zsmul,a.zsmul]

theorem angle_class (p : Continuous w) : ∃ a b, SameClass w (Graph.form a b) := by
  obtain ⟨g,c,k⟩ := plane_log (p.comp wrap_quotient.continuous)
  obtain ⟨a,l⟩ := real_step (w:=w) c k (2,0) (fun z => by
    apply Prod.ext
    · exact AddCircle.coe_add_period ..
    exact congrArg phase (add_zero z.2))
  obtain ⟨b,h⟩ := real_step (w:=w) c k (0,2) (fun z => by
    apply Prod.ext
    · exact congrArg phase (add_zero z.1)
    exact AddCircle.coe_add_period ..)
  let f (z : Plane) := g z - (a*z.1+b*z.2)
  have j : Continuous f := by unfold f;fun_prop
  have t : Function.Periodic f (2,0) := fun z => by simp only [f,l,Prod.fst_add,Prod.snd_add];ring
  have u : Function.Periodic f (0,2) := fun z => by simp only [f,h,Prod.fst_add,Prod.snd_add];ring
  obtain ⟨v,d,e⟩ := angle_factor j t u
  refine ⟨a,b,v,d,fun z => ?_⟩
  obtain ⟨z,rfl⟩ := wrap_quotient.surjective z
  rw [e]
  change phase (g z) - phase (a*z.1+b*z.2) = _
  rw [k,← Graph.form_phase]
  rfl

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
