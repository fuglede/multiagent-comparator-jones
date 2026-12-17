import ArborescentTopology.RectifyLift

/-!
# Reduction of the affine gluing condition to the identity winding matrix
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

def Trivial (e : Torus ≃ₜ Torus) :=
  ∃ H : Isotopy Torus, (∀ x, H.atTime 0 x = x) ∧ H.atTime 1 = e

theorem Degree.isotopy (H : Isotopy Torus) (p : Degree (H.atTime 0) A) :
    Degree (H.atTime 1) A := by
  refine ⟨SameClass.trans (v:=Prod.fst ∘ H.atTime 0) ?_ p.first,
    SameClass.trans (v:=Prod.snd ∘ H.atTime 0) ?_ p.second⟩
  · exact (SameClass.homotopy _ H.forward.fst (fun _ => rfl) (fun _ => rfl)).symm
  exact (SameClass.homotopy _ H.forward.snd (fun _ => rfl) (fun _ => rfl)).symm

theorem Degree.translate (p : Degree f A) (v : Torus) : Degree (fun z => f z+v) A := by
  obtain ⟨y,rfl⟩ := wrap_quotient.surjective v
  refine ⟨SameClass.trans (v:=Prod.fst ∘ f)
    ⟨fun _ => y.1,continuous_const,?_⟩ p.first,SameClass.trans (v:=Prod.snd ∘ f)
    ⟨fun _ => y.2,continuous_const,?_⟩ p.second⟩ <;>
    intro z <;> simp only [Function.comp_apply,Prod.fst_add,Prod.snd_add,add_sub_cancel_left] <;> rfl

theorem mark_degree (u : M.Marking) : Degree (Branched.lift u) u.linearPart := by
  let v : Torus := wrap (u.offset.q,u.offset.p)
  have k : Branched.lift u = fun z => model u.linearPart z + v := by
    funext z
    obtain ⟨x,rfl⟩ := wrap_quotient.surjective z
    rw [model,lift_wrap,lift_wrap]
    change wrap _ = wrap (Pillow.affine _ x + ((u.offset.q:ℝ),(u.offset.p:ℝ)))
    simp [Pillow.affine,shift];rfl
  rw [k]
  exact (model_degree _).translate v

theorem affine_degree {s : ℤ} (k : Graph.AffineClass s e) (p : Degree e A) :
    A.det = s := by
  obtain ⟨H,g,v,u,j,rfl⟩ := k
  have b : Degree (H.atTime 0) g.linearPart := by
    rw [funext j]
    exact (mark_degree _).translate v
  rw [p.unique (Degree.isotopy H b),u]

theorem Degree.reduce (p : Degree e A) (c : ∀ h d, Displacement h d → Trivial h) :
    Graph.AffineClass A.det e := by
  obtain ⟨L,u,k⟩ := normalize p
  obtain ⟨d,r⟩ := k.displacement
  obtain ⟨H,i,j⟩ := c _ d r
  refine ⟨H.compose (Isotopy.constant L),⟨A,⟨0,0⟩⟩,0,rfl,fun x => ?_,?_⟩
  · change H.atTime 0 (L x) = _
    rw [i,add_zero,u]
    rfl
  change L.trans (H.atTime 1) = e
  rw [j]
  exact Homeomorph.ext (fun x => by simp)

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
