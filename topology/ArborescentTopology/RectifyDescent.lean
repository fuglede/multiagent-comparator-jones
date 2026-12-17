import ArborescentTopology.RectifyClass

/-!
# Descend equivariant isotopies of the plane to the torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

def Commutes (H : Plane ≃ₜ Plane) := ∀ x k, H (period x k) = period (H x) k

variable {H K : Plane ≃ₜ Plane}

theorem Commutes.inverse (p : Commutes H) : Commutes H.symm := by
  intro x k
  apply H.injective
  rw [H.apply_symm_apply,p,H.apply_symm_apply]

theorem Commutes.comp (p : Commutes H) (q : Commutes K) : Commutes (K.trans H) := by
  intro x k
  rw [Homeomorph.trans_apply,q,p,Homeomorph.trans_apply]

def baseMap (H : Plane ≃ₜ Plane) (x : Torus) :=
  wrap (H (Function.surjInv wrap_quotient.surjective x))

theorem Commutes.induced (p : Commutes H) (x : Plane) :
    baseMap H (wrap x) = wrap (H x) := by
  obtain ⟨k,e⟩ := wrap_eq.mp (Function.rightInverse_surjInv wrap_quotient.surjective (wrap x))
  rw [baseMap,e,p,wrap_period]

theorem Commutes.injective (p : Commutes H) : Function.Injective (baseMap H) := by
  intro x y g
  obtain ⟨u,rfl⟩ := wrap_quotient.surjective x
  obtain ⟨v,rfl⟩ := wrap_quotient.surjective y
  rw [p.induced,p.induced] at g
  obtain ⟨k,l⟩ := wrap_eq.mp g
  exact wrap_eq.mpr ⟨k,H.injective (l.trans (p v k).symm)⟩

theorem Commutes.bijective (p : Commutes H) : Function.Bijective (baseMap H) := by
  refine ⟨p.injective,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := wrap_quotient.surjective y
  exact ⟨wrap (H.symm x),by rw [p.induced,H.apply_symm_apply]⟩

theorem descend (A : Isotopy Plane) (p : ∀ t, Commutes (A.atTime t)) :
    ∃ B : Isotopy Torus, ∀ t x, B.atTime t (wrap x) = wrap (A.atTime t x) := by
  have v : Continuous (fun z : I × Torus => baseMap (A.atTime z.1) z.2) := by
    apply (IsOpenQuotientMap.id.prodMap wrap_quotient).isQuotientMap.continuous_iff.mpr
    exact (wrap_quotient.continuous.comp A.forward).congr fun z =>
      ((p z.1).induced z.2).symm
  obtain ⟨B,h⟩ := Isotopy.of_compact _ v (fun t => (p t).bijective)
  exact ⟨B,fun t x => (h _ _).trans ((p t).induced x)⟩

def Straight (H : Plane ≃ₜ Plane) :=
  ∃ A : Isotopy Plane, (∀ t, Commutes (A.atTime t)) ∧
    (∀ x, A.atTime 0 x = x) ∧ A.atTime 1 = H

theorem Straight.comp (p : Straight H) (q : Straight K) : Straight (K.trans H) := by
  obtain ⟨A,a,b,rfl⟩ := p
  obtain ⟨B,c,d,rfl⟩ := q
  exact ⟨A.compose B,fun t => (a t).comp (c t),fun x => (b _).trans (d x),rfl⟩

theorem Straight.inverse (p : Straight H) : Straight H.symm := by
  obtain ⟨A,a,b,rfl⟩ := p
  refine ⟨A.inverse,fun t => (a t).inverse,fun x => ?_,rfl⟩
  exact (A.atTime 0).symm_apply_eq.mpr (b x).symm

theorem Straight.trivial (p : Straight H) (k : ∀ x, wrap (H x) = e (wrap x)) : Trivial e := by
  obtain ⟨A,a,b,rfl⟩ := p
  obtain ⟨B,r⟩ := descend A a
  refine ⟨B,fun x => ?_,Homeomorph.ext (fun y => ?_)⟩
  · obtain ⟨x,rfl⟩ := wrap_quotient.surjective x
    rw [r,b]
  obtain ⟨y,rfl⟩ := wrap_quotient.surjective y
  rw [r,k]

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
