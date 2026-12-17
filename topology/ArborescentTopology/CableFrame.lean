import ArborescentTopology.CableTransition

/-!
# A tubular chart in three-space and its embedding into the three-sphere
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

structure Frame where
  place : Normal → Space
  embedding : IsOpenEmbedding place

theorem embed_open : IsOpenEmbedding Brown.embedPt :=
  (isOpen_ne_fun continuous_id (continuous_const (y:=Brown.north))).isOpenEmbedding_subtypeVal.comp
    Brown.chart.isOpenEmbedding

theorem core_cont : Continuous core := continuous_id.prodMk continuous_const

theorem core_inj : Function.Injective core := fun _ _ g => congrArg Prod.fst g

theorem side_cont (r) : Continuous (sideCurve r) := continuous_id.prodMk continuous_const

theorem side_inj (r) : Function.Injective (sideCurve r) := fun _ _ g => congrArg Prod.fst g

theorem side_off (h : 0 < r) (z) : sideCurve r z ∈ punctured :=
  (punctured_iff _).mpr (fun e => h.ne' (congrArg Prod.fst e))

namespace Frame

def spatial (A : Frame) := Brown.embedPt ∘ A.place

theorem spatial_open (A : Frame) : IsOpenEmbedding A.spatial :=
  embed_open.comp A.embedding

def axis (A : Frame) := A.place ∘ core

def knot (A : Frame) := A.spatial ∘ core

def twin (A : Frame) (r : ℝ) := linkMap A.axis (A.place ∘ sideCurve r)

theorem axis_cont (A : Frame) : Continuous A.axis := A.embedding.continuous.comp core_cont

theorem axis_inj (A : Frame) : Function.Injective A.axis := A.embedding.injective.comp core_inj

theorem twin_cont (A : Frame) (r) : Continuous (A.twin r) :=
  linkMap_cont A.axis_cont (A.embedding.continuous.comp (side_cont r))

theorem twin_inj (A : Frame) (h : 0 < r) : Function.Injective (A.twin r) := by
  refine linkMap_inj A.axis_inj (A.embedding.injective.comp (side_inj _)) ?_
  rintro z ⟨x,g⟩
  exact side_off h z ⟨x,A.embedding.injective g⟩

theorem deform {u v : Angle → Normal} (A : Frame)
    (p : Curves punctured u v) (e : Angle ≃ₜ Angle) :
    Deforms (linkMap (A.axis ∘ e) (A.place ∘ u)) (linkMap (A.axis ∘ e) (A.place ∘ v)) := by
  refine (p.map A.embedding.continuous.continuousOn A.embedding.injective.injOn
    (W:=(range (A.axis ∘ e))ᶜ) ?_).pair
    (A.axis_cont.comp e.continuous) (A.axis_inj.comp e.injective)
  rintro z h ⟨x,g⟩
  exact h ⟨e x,A.embedding.injective g⟩

theorem resize (A : Frame) (h : 0 < r) (k : 0 < s) : Deforms (A.twin r) (A.twin s) :=
  A.deform (side_join h k) (Homeomorph.refl _)

end Frame

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
