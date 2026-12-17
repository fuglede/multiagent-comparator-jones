import ArborescentTopology.RectifyMatrix

/-!
# Normalize a torus homeomorphism by its unimodular linear part
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

theorem Degree.inverses (p : Degree e A) (q : Degree e.symm B) :
    A.mul B = M.one ∧ B.mul A = M.one := by
  have t := p.comp q e.symm.continuous
  have u := q.comp p e.continuous
  rw [show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply] at t
  rw [show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply] at u
  exact ⟨t.unique identity,u.unique identity⟩

theorem Degree.det (p : Degree e A) : A.det = 1 ∨ A.det = -1 := by
  obtain ⟨B,q⟩ := matrix e.symm.continuous
  have h : A.det * B.det = 1 := by rw [← M.det_mul,(p.inverses q).1];rfl
  exact Int.isUnit_iff.mp ⟨⟨_,_,h,(mul_comm _ _).trans h⟩,rfl⟩

def model (A : M) := Branched.lift ⟨A,⟨0,0⟩⟩

theorem model_action (A : M) (z : Torus) :
    model A z = (Graph.form A.a A.b z,Graph.form A.c A.d z) := by
  obtain ⟨x,rfl⟩ := wrap_quotient.surjective z
  rw [model,lift_wrap]
  change wrap _ = (Graph.form _ _ (phase x.1,phase x.2),Graph.form _ _ (phase x.1,phase x.2))
  rw [Graph.form_phase,Graph.form_phase]
  simp [Pillow.affine,shift,Pillow.linear,wrap]

theorem model_degree (A) : Degree (model A) A := by
  rw [show model A = _ from funext (model_action A)]
  exact ⟨SameClass.refl _,SameClass.refl _⟩

theorem model_product (A B : M) (x : Torus) :
    model A (model B x) = model (A.mul B) x := by
  rw [model_action,model_action,model_action]
  simp only [Graph.form,M.mul,smul_add,add_smul,mul_smul]
  apply Prod.ext <;> dsimp only <;> abel

def standard (l : A.mul B = M.one) (r : B.mul A = M.one) : Torus ≃ₜ Torus where
  toFun := model A
  invFun := model B
  left_inv t := by rw [model_product,r];exact lift_id _
  right_inv t := by rw [model_product,l];exact lift_id _
  continuous_toFun := lift_continuous _
  continuous_invFun := lift_continuous _

theorem normalize (p : Degree e A) :
    ∃ (L : Torus ≃ₜ Torus), (∀ z, L z = model A z) ∧ Degree (L.symm.trans e) M.one := by
  obtain ⟨B,q⟩ := matrix e.symm.continuous
  obtain ⟨l,r⟩ := p.inverses q
  refine ⟨standard l r,fun _ => rfl,?_⟩
  rw [← l]
  exact p.comp (model_degree B) (standard l r).symm.continuous

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
