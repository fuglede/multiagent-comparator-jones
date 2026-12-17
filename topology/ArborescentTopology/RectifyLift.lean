import ArborescentTopology.RectifyLinear

/-!
# Plane lifts of torus homeomorphisms with identity winding matrix
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

structure Displacement (e : Torus ≃ₜ Torus) (d : Torus → Plane) : Prop where
  cont : Continuous d
  change : ∀ z, e z = z + wrap (d z)

variable {d : Torus → Plane}

theorem Degree.displacement (p : Degree e M.one) : ∃ d, Displacement e d := by
  obtain ⟨u,c,t⟩ := p.first.trans identity.first.symm
  obtain ⟨v,l,r⟩ := p.second.trans identity.second.symm
  refine ⟨fun z => (u z,v z),c.prodMk l,fun z => Prod.ext ?_ ?_⟩
  · exact (add_sub_cancel z.1 (e z).1).symm.trans (congrArg (z.1 + ·) (t z).symm)
  exact (add_sub_cancel z.2 (e z).2).symm.trans (congrArg (z.2 + ·) (r z).symm)

theorem Displacement.degree (p : Displacement e d) : Degree e M.one := by
  refine ⟨SameClass.trans (v:=Prod.fst) ⟨_,p.cont.fst,?_⟩ identity.first,
    SameClass.trans (v:=Prod.snd) ⟨_,p.cont.snd,?_⟩ identity.second⟩
  · intro z
    simp only [Function.comp_apply,p.change,Prod.fst_add,add_sub_cancel_left]
    rfl
  intro z
  simp only [Function.comp_apply,p.change,Prod.snd_add,add_sub_cancel_left]
  rfl

theorem Displacement.up (p : Displacement e d) (x : Plane) :
    wrap (x + d (wrap x)) = e (wrap x) := (p.change (wrap x)).symm

theorem Displacement.down (p : Displacement e d) (x : Plane) :
    wrap (x - d (e.symm (wrap x))) = e.symm (wrap x) := by
  change wrap x - wrap (d _) = _
  apply sub_eq_iff_eq_add.mpr
  rw [← p.change,e.apply_symm_apply]

def raised (p : Displacement e d) : Plane ≃ₜ Plane where
  toFun x := x + d (wrap x)
  invFun x := x - d (e.symm (wrap x))
  left_inv x := by dsimp only;rw [p.up,e.symm_apply_apply,add_sub_cancel_right]
  right_inv x := by dsimp only;rw [p.down,sub_add_cancel]
  continuous_toFun := continuous_id.add (p.cont.comp wrap_quotient.continuous)
  continuous_invFun := continuous_id.sub (p.cont.comp
    (e.symm.continuous.comp wrap_quotient.continuous))

theorem raised_period (p : Displacement e d) (x : Plane) (k : V) :
    raised p (period x k) = period (raised p x) k := by
  change period x k + d (wrap (period x k)) = period (x+d (wrap x)) k
  rw [wrap_period]
  ext <;> simp [period] <;> ring

theorem raised_bound (p : Displacement e d) :
    ∃ B : ℝ, ∀ x, ‖raised p x - x‖ ≤ B := by
  obtain ⟨B,h⟩ := isCompact_univ.exists_bound_of_continuousOn p.cont.continuousOn
  refine ⟨B,fun x => ?_⟩
  change ‖x + d (wrap x) - x‖ ≤ B
  rw [add_sub_cancel_left]
  exact h _ (mem_univ _)

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
