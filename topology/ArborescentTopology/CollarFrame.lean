import ArborescentTopology.CollarRadius

/-!
# An open tubular chart from a planar strip with embedded lift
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

def narrowStrip (F : Angle × ℝ → Plane) (r : ℝ) :=
  F ∘ Prod.map (id : Angle → Angle) (narrow r)

theorem Fits.open_strip (h : Fits F g r) (p : Immersed F) (t : 0 < r) :
    IsOpenMap (narrowStrip F r) := by
  have a : Continuous (Prod.map (id : Angle → Angle) (narrow r)) :=
    continuous_id.prodMap (narrow_cont t)
  refine cylinder_open (p.cont.comp a) fun z => ?_
  obtain ⟨U,q,l⟩ := h.1 _ (narrow_small t z.2) z.1
  exact ⟨_,(a.tendsto z) q,l.comp
    (Function.injective_id.prodMap (narrow_strict t).injective).injOn (mapsTo_preimage _ _)⟩

def addHeight (g : Angle → ℝ) (q : Continuous g) :
    (Angle × ℝ) × ℝ ≃ₜ (Angle × ℝ) × ℝ where
  toFun p := (p.1,g p.1.1 + p.2)
  invFun p := (p.1,p.2 - g p.1.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_left ..)
  right_inv p := Prod.ext rfl (add_sub_cancel ..)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def param (F : Angle × ℝ → Plane) (g : Angle → ℝ) (r : ℝ) :=
  stack F g ∘ Prod.map (id : Angle → Angle) (narrowPlane r)

theorem Fits.open_param (h : Fits F g r) (p : Immersed F) (q : Continuous g) (t : 0 < r) :
    IsOpenMap (param F g r) := by
  have a := (Homeomorph.prodAssoc Angle ℝ ℝ).symm.isOpenMap
  have b := (IsOpenMap.id (X:=Angle × ℝ)).prodMap (narrow_open t)
  exact ((h.open_strip p t).prodMap IsOpenMap.id).comp
    ((addHeight g q).isOpenMap.comp (b.comp a))

def frame (p : Immersed F) (q : Continuous g) (t : 0 < r) (h : Fits F g r) : Frame where
  place := param F g r
  embedding := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((stack_cont p.cont q).comp (continuous_id.prodMap
        ((narrow_cont t).prodMap (narrow_cont t)))) ?_ (h.open_param p q t)
    have j := (narrow_strict t).injective
    intro x y e
    exact (Function.injective_id.prodMap (j.prodMap j))
      (h.2 (small t x.2) (small t y.2) e)

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
