import ArborescentTopology.CableFrame

/-!
# Recovering the transition map of two tubes from an ambient isotopy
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

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

namespace Frame

variable {A B : Frame} {H : Isotopy RoundThree}

def Matches (A B : Frame) (H : Isotopy RoundThree) (e : Angle ≃ₜ Angle) :=
  ∀ z, H.atTime 1 (A.knot z) = B.knot (e z)

def overlap (A B : Frame) (H : Isotopy RoundThree) :=
  (H.atTime 1 ∘ A.spatial) ⁻¹' range B.spatial

def coordinates (A B : Frame) (H : Isotopy RoundThree) :=
  Function.invFun B.spatial ∘ H.atTime 1 ∘ A.spatial

theorem overlap_open (A B : Frame) (H) : IsOpen (A.overlap B H) :=
  B.spatial_open.isOpen_range.preimage ((H.atTime 1).continuous.comp A.spatial_open.continuous)

theorem read_back {u} (h : u ∈ A.overlap B H) :
    B.spatial (A.coordinates B H u) = H.atTime 1 (A.spatial u) :=
  Function.invFun_eq h

theorem Matches.transition (p : Matches A B H e) :
    Transition (A.overlap B H) e (A.coordinates B H) := by
  have t (z) : core z ∈ A.overlap B H := ⟨core (e z),(p z).symm⟩
  refine ⟨?_,?_,t,fun z => B.spatial_open.injective ((read_back (t z)).trans (p z))⟩
  · apply B.spatial_open.isEmbedding.continuousOn_iff.mpr
    exact ((H.atTime 1).continuous.comp A.spatial_open.continuous).continuousOn.congr
      (fun _ h => read_back h)
  intro x a y b g
  exact A.spatial_open.injective ((H.atTime 1).injective
    ((read_back a).symm.trans ((congrArg B.spatial g).trans (read_back b))))

theorem align (p : Ambient (range A.knot) (range B.knot)) :
    ∃ (H : Isotopy RoundThree) (e : Angle ≃ₜ Angle),
      (∀ x, H.atTime 0 x = x) ∧ Matches A B H e := by
  obtain ⟨H,z,h⟩ := p
  rw [← range_comp] at h
  let m := (H.atTime 1).isOpenEmbedding.comp A.spatial_open
  let u := (m.isEmbedding.comp (core_cont.isClosedEmbedding core_inj).isEmbedding).toHomeomorph
  let v := (B.spatial_open.isEmbedding.comp
    (core_cont.isClosedEmbedding core_inj).isEmbedding).toHomeomorph
  let g := u.trans (Homeomorph.setCongr h)
  exact ⟨H,g.trans v.symm,z,fun x => congrArg Subtype.val (v.apply_symm_apply (g x)).symm⟩

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
