import ArborescentTopology.TreeEquivalence
import ArborescentTopology.Cylinder

/-!
# Extending a torus isotopy over a piece and changing its attaching map
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
variable {i : Torus → X} {j : Torus → Y}

theorem extend_boundary (F : Charts.Collar i) (H : Isotopy Torus) :
    ∃ e : X ≃ₜ X, ∀ t, e (i (H.atTime 0 t)) = i (H.atTime 1 t) := by
  obtain ⟨S⟩ := strip F
  let R := H.inverse.cylinder.atTime 1
  have b (t) : R (base t) = base t := H.inverse.cylinder_free _ t
  have c : Joint S.foot base (Subtype.val : S.rest → X) (S.place ∘ R) := by
    refine ⟨IsEmbedding.subtypeVal,S.embed.comp R.isEmbedding,fun x y => ?_⟩
    rw [Function.comp_apply,S.whole.meet]
    constructor
    · rintro ⟨t,h,k⟩
      exact ⟨t,h,R.injective (k.trans (b t).symm)⟩
    rintro ⟨t,h,rfl⟩
    exact ⟨t,h,b t⟩
  have p : Spans (Subtype.val : S.rest → X) (S.place ∘ R) := by
    intro x
    rcases S.covers x with h|⟨z,rfl⟩
    · exact .inl h
    obtain ⟨v,rfl⟩ := R.surjective z
    exact .inr ⟨v,rfl⟩
  obtain ⟨e,_,w⟩ := S.whole.equivalence c S.covers p
  refine ⟨e,fun t => ?_⟩
  have a : R (atWall (H.atTime 0 t)) = atWall (H.atTime 1 t) := by
    have d := H.inverse.cylinder_end (H.atTime 0 t)
    change R _ = (1,H.atTime 1 ((H.atTime 0).symm (H.atTime 0 t))) at d
    rwa [Homeomorph.symm_apply_apply] at d
  rw [← S.wall,← S.wall,w,Function.comp_apply,a]

theorem Tree.change (d : Tree i) (H : Isotopy Torus)
    (a : Tree (i ∘ H.atTime 0)) : Tree (i ∘ H.atTime 1) := by
  obtain ⟨F⟩ := d.covered.collar
  obtain ⟨e,h⟩ := extend_boundary F H
  exact .copy e h a

theorem Tree.isotopic (d : Tree i) (H : Isotopy Torus) (g : M.Marking)
    (t : g.linearPart.det = 1) (a : ∀ z, H.atTime 0 z = lift g z) :
    Tree (i ∘ H.atTime 1) := by
  apply d.change H
  rw [show ⇑(H.atTime 0) = lift g from funext a]
  exact d.mark g t

theorem glue_isotopic (d : Tree i) (u : Tree j) (H : Isotopy Torus) (g : M.Marking)
    (t : g.linearPart.det = -1) (a : ∀ z, H.atTime 0 z = lift g z)
    {f : X → W} {q : Y → W} (s : Joint i (j ∘ H.atTime 1) f q) (w : Spans f q) :
    ClosedTree W := by
  obtain ⟨k,h,m⟩ := reverse_chart g t
  let R := H.compose (Isotopy.constant seam)
  have r : ∀ z, R.atTime 0 z = lift k z := by
    intro z
    change H.atTime 0 (seam z) = _
    rw [a,m,Function.comp_apply]
    exact congrArg (lift k) (seam.symm_apply_apply _)
  have y : j ∘ H.atTime 1 = (j ∘ R.atTime 1) ∘ lift Geometry.reflection := by
    funext z
    exact congrArg (j ∘ H.atTime 1) (seam.symm_apply_apply z).symm
  rw [y] at s
  exact .glue d (u.isotopic R k h r) _ (by decide) s w

end Jones.Arborescent.Pillow.Geometry.Graph
