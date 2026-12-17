import ArborescentTopology.RectifyMotion

/-!
# Reduce the torus gluing problem to independent motions of the coordinate lines
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

variable {H K : Plane ≃ₜ Plane} {x y : Plane} {t : I}

theorem Straight.commutes (p : Straight H) : Commutes H := by
  obtain ⟨A,h,_,rfl⟩ := p
  exact h 1

theorem Straight.cancel (k : Straight K) (h : Straight (H.trans K)) : Straight H := by
  have v := k.inverse.comp h
  rwa [show (H.trans K).trans K.symm = H by ext x <;> simp] at v

def Align (b : Bool) (H : Plane ≃ₜ Plane) :=
  ∃ K : Plane ≃ₜ Plane, Straight K ∧ (∀ t, K (H (t,0)) = (t,0)) ∧
    (b = true → ∀ t, K (H (0,t)) = (0,t))

theorem Commutes.straight_of_axes (p : Commutes H) (a : Align false H)
    (b : ∀ F, Commutes F → (∀ t, F (t,0) = (t,0)) → Align true F) : Straight H := by
  obtain ⟨K,u,r,_⟩ := a
  obtain ⟨G,v,s,t⟩ := b (H.trans K) (u.commutes.comp p) r
  apply u.cancel
  apply v.cancel
  apply Framed.straight
  refine ⟨v.commutes.comp (u.commutes.comp p),?_⟩
  rintro ⟨x,y⟩ (k|k)
  · change x = 0 at k
    subst x
    exact t rfl _
  change y = 0 at k
  subst y
  exact s _

theorem Degree.affine_of_axes (p : Degree e A)
    (a : ∀ F, Commutes F → Align false F)
    (b : ∀ F, Commutes F → (∀ t, F (t,0) = (t,0)) → Align true F) :
    Graph.AffineClass A.det e := by
  apply p.reduce
  intro h d g
  have u : Commutes (raised g) := raised_period g
  exact (u.straight_of_axes (a _ u) b).trivial g.up

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
