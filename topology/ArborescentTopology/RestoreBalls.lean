import ArborescentTopology.HemiArcs

/-!
# Restoring both summands by attaching the round diameter pair
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch
open Comparison (hemi hemi_eq hemi_wall hemi_embed)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K L M : Set RoundThree} {A B : Set Ball} {S T : Set X} {x y : X}

open Ball

attribute [local irreducible] Ball.pt Three.round hem polarBlock

open Extremal (closeCap)

theorem hemisphere_joint (e : RoundThree ≃ₜ RoundThree) :
    Joint polarEdge polarEdge (e ∘ hemi false) (e ∘ hemi true) := by
  refine ⟨e.isEmbedding.comp (hemi_embed _),e.isEmbedding.comp (hemi_embed _),?_⟩
  intro x y
  rw [Function.comp_apply,Function.comp_apply,e.injective.eq_iff,hemi_eq]
  constructor
  · rintro ⟨rfl,u⟩
    obtain ⟨z,f⟩ := (polar_boundary _).mpr ((mem_edge _).mpr (u.resolve_left (by decide)))
    exact ⟨z,f.symm,f.symm⟩
  rintro ⟨z,rfl,rfl⟩
  exact ⟨rfl,.inr ((mem_edge _).mp ((polar_boundary _).mp ⟨z,rfl⟩))⟩

theorem hemisphere_span (e : RoundThree ≃ₜ RoundThree) :
    Spans (e ∘ hemi false) (e ∘ hemi true) := by
  intro w
  obtain ⟨y,rfl⟩ := e.surjective w
  obtain ⟨⟨i,x⟩,a⟩ := stitch_onto (Three.round.symm y)
  have f : hemi i x = y := (congrArg Three.round a).trans (Three.round.apply_symm_apply _)
  cases i
  · exact .inl ⟨x,congrArg e f⟩
  exact .inr ⟨x,congrArg e f⟩

theorem restores_ball {P : Punctured Ball} (i : P.edge = polarEdge) (u : Set.range P.strand = A)
    (e : RoundThree ≃ₜ RoundThree) (s : e '' halves A rays = L) : Restores P L := by
  let f := e ∘ hemi false
  let g := e ∘ hemi true
  have d := hemisphere_joint e
  refine ⟨f,g ∘ polarBlock.symm,⟨d.left,d.right.comp polarBlock.symm.isEmbedding,?_⟩,?_,?_⟩
  · intro x y
    rw [i,Function.comp_apply,d.meet]
    exact exists_congr fun z =>
      and_congr_right fun _ => polarBlock.symm.injective.eq_iff
  · intro w
    rcases hemisphere_span e w with h|⟨z,h⟩
    · exact .inl h
    exact .inr ⟨polarBlock z,by rw [Function.comp_apply,Homeomorph.symm_apply_apply];exact h⟩
  change L = Set.range (f ∘ P.strand) ∪ Set.range (g ∘ polarEnd)
  rw [Set.range_comp,Set.range_comp,u,polar_range,← s,halves,Set.image_union,
    Set.image_image,Set.image_image]
  rfl

theorem halves_sum (a : StandardNear A poles) (b : StandardNear B poles)
    (e g k : RoundThree ≃ₜ RoundThree) (d : e '' halves A B = K)
    (l : g '' halves A rays = L) (r : k '' halves B rays = M) (h : IsCircle (halves A B)) :
    KnotSum K L M := by
  obtain ⟨s,t⟩ := halves_segments a b h
  obtain ⟨P,i,u⟩ := punctured_ball a s
  obtain ⟨Q,j,v⟩ := punctured_ball b t
  refine ⟨Ball,Ball,_,_,P,Q,e ∘ hemi false,e ∘ hemi true,
    restores_ball i u g l,restores_ball j v k r,?_,hemisphere_span e,?_⟩
  · rw [i,j]
    exact hemisphere_joint e
  rw [Set.range_comp,Set.range_comp,u,v,← d,halves,Set.image_union,Set.image_image,
    Set.image_image]
  rfl

theorem restored_circle (h : Segment A (polarEnd 0) (polarEnd 1))
    (a : StandardNear A poles) : IsCircle (halves A rays) := by
  have k : Segment rays (polarEnd 0) (polarEnd 1) := by
    rw [← polar_range]
    exact Segment.mk (polarBlock.symm.continuous.comp axis_embedding.continuous)
      (polarBlock.symm.injective.comp axis_embedding.injective) rfl rfl
  have t := k.image (hemi_embed true).continuous (hemi_embed true).injective
  have f {x} (u : x = polarEnd 0 ∨ x = polarEnd 1) : hemi false x = hemi true x :=
    hemi_eq.mpr ⟨rfl,.inr ((mem_edge x).mp ((rim_pair a x).mpr u).1)⟩
  rw [← f (.inl rfl),← f (.inr rfl)] at t
  have b : StandardNear rays poles := ⟨0,zero_lt_one,fun _ e => rays_pt e.ne'⟩
  exact (h.image (hemi_embed false).continuous (hemi_embed false).injective).circuit t
    (fun z c d => (halves_meet a b z).mp ⟨c,d⟩)

end Jones.Arborescent.Pillow.Geometry.Direct
