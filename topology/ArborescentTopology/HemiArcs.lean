import ArborescentTopology.PolarRays

/-!
# The two proper arcs and the separating sphere in a collared cut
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

theorem polar_ends : polarEnd 0 ≠ polarEnd 1 := fun h =>
  zero_ne_one (axis_embedding.injective (polarBlock.symm.injective h))

theorem rim_pair (a : StandardNear A poles) (x : Ball) :
    x ∈ Ball.edge ∩ A ↔ x = polarEnd 0 ∨ x = polarEnd 1 := by
  rw [← polar_intersection,Set.mem_inter_iff,Set.mem_inter_iff]
  apply and_congr_right
  intro h
  obtain ⟨p,rfl⟩ := (mem_edge _).mp h
  obtain ⟨_,u,f⟩ := a
  exact (f 1 u p).trans (rays_pt one_ne_zero p).symm

theorem interior_arc (a : StandardNear A poles) (i : Bool) :
    ¬ hemi i '' A ⊆ Set.range (hemi (!i)) := by
  obtain ⟨c,k,v⟩ := a
  obtain ⟨t,l,r⟩ := exists_between k
  intro e
  have b := (v t l _).mpr (show mark (false,false) ∈ poles from ⟨_,rfl⟩)
  obtain ⟨y,h⟩ := e ⟨_,b,rfl⟩
  obtain ⟨p,u⟩ := (hemi_eq.mp h.symm).2.resolve_left (by cases i <;> decide)
  exact r.ne (pt_eq.mp u).1.symm

def halves (A B : Set Ball) := hemi false '' A ∪ hemi true '' B

theorem halves_round (A B : Set Ball) : halves A B = Three.round '' link A B := by
  rw [link,Set.image_union,Set.image_image,Set.image_image]
  rfl

theorem halves_meet (a : StandardNear A poles) (b : StandardNear B poles) (z : RoundThree) :
    z ∈ (hemi false '' A) ∩ (hemi true '' B) ↔
      z = hemi false (polarEnd 0) ∨ z = hemi false (polarEnd 1) := by
  constructor
  · rintro ⟨⟨x,h,rfl⟩,⟨y,_,e⟩⟩
    have d := (mem_edge _).mpr ((hemi_eq.mp e.symm).2.resolve_left (by decide))
    exact ((rim_pair a x).mp ⟨d,h⟩).imp (congrArg _) (congrArg _)
  have f (x) (u : x = polarEnd 0 ∨ x = polarEnd 1) :
      hemi false x ∈ (hemi false '' A) ∩ (hemi true '' B) := by
    obtain ⟨d,v⟩ := (rim_pair a x).mpr u
    exact ⟨⟨x,v,rfl⟩,x,((rim_pair b x).mpr u).2,
      hemi_eq.mpr ⟨rfl,.inr ((mem_edge x).mp d)⟩⟩
  rintro (rfl|rfl)
  · exact f _ (.inl rfl)
  exact f _ (.inr rfl)

theorem half_closed (a : StandardNear A poles) (b : StandardNear B poles)
    (h : IsCircle (halves A B)) : IsClosed (hemi false '' A) ∧ IsClosed (hemi true '' B) := by
  have k : IsClosed (halves A B) := by
    obtain ⟨_,i,e⟩ := h.embedding
    rw [← e]
    exact (isCompact_range i.continuous).isClosed
  have l : hemi false '' A = halves A B ∩ Set.range (hemi false) := by
    refine Set.Subset.antisymm (Set.subset_inter Set.subset_union_left (Set.image_subset_range _ _)) ?_
    rintro z ⟨p|⟨y,t,rfl⟩,x,u⟩
    · exact p
    obtain ⟨rfl,v⟩ := hemi_eq.mp u
    have e := (mem_edge _).mpr (v.resolve_left (by decide))
    exact ⟨_,((rim_pair a _).mpr ((rim_pair b _).mp ⟨e,t⟩)).2,u⟩
  have r : hemi true '' B = halves A B ∩ Set.range (hemi true) := by
    refine Set.Subset.antisymm (Set.subset_inter Set.subset_union_right (Set.image_subset_range _ _)) ?_
    rintro z ⟨⟨y,t,rfl⟩|p,x,u⟩
    · obtain ⟨rfl,v⟩ := hemi_eq.mp u
      have e := (mem_edge _).mpr (v.resolve_left (by decide))
      exact ⟨_,((rim_pair b _).mpr ((rim_pair a _).mp ⟨e,t⟩)).2,u⟩
    exact p
  exact ⟨l.symm ▸ k.inter (isCompact_range (hemi_embed false).continuous).isClosed,
    r.symm ▸ k.inter (isCompact_range (hemi_embed true).continuous).isClosed⟩

theorem halves_segments (a : StandardNear A poles) (b : StandardNear B poles)
    (h : IsCircle (halves A B)) :
    Segment A (polarEnd 0) (polarEnd 1) ∧ Segment B (polarEnd 0) (polarEnd 1) := by
  obtain ⟨l,r⟩ := half_closed a b h
  obtain ⟨s,t⟩ := split_circle h l r
    (fun e => interior_arc a false (e.trans (Set.image_subset_range _ _)))
    (fun e => interior_arc b true (e.trans (Set.image_subset_range _ _)))
    ((hemi_embed false).injective.ne polar_ends) (halves_meet a b)
  have f {x} (u : x = polarEnd 0 ∨ x = polarEnd 1) : hemi false x = hemi true x :=
    hemi_eq.mpr ⟨rfl,.inr ((mem_edge x).mp ((rim_pair a x).mpr u).1)⟩
  rw [f (.inl rfl),f (.inr rfl)] at t
  exact ⟨segment_pull (hemi_embed _) s,segment_pull (hemi_embed _) t⟩

theorem punctured_ball (a : StandardNear A poles) (s : Segment A (polarEnd 0) (polarEnd 1)) :
    ∃ P : Punctured Ball, P.edge = polarEdge ∧ Set.range P.strand = A := by
  obtain ⟨p,i,rfl⟩ := s
  have v : IsEmbedding polarEdge := polarBlock.symm.isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨⟨polarEdge,v,p,(p.continuous.isClosedEmbedding i).isEmbedding,?_⟩,rfl,rfl⟩
  intro z t
  constructor
  · intro e
    have d := (rim_pair (A := Set.range p) a (p t)).mp
      ⟨(polar_boundary _).mp ⟨_,e⟩,t,rfl⟩
    have l : t = 0 ∨ t = 1 :=
      d.imp (fun j => i (j.trans p.source.symm)) (fun j => i (j.trans p.target.symm))
    apply polarBlock.symm.injective
    rcases l with rfl|rfl
    · exact e.trans p.source
    exact e.trans p.target
  intro e
  have d : EndPoint t := (axis_skin t).mp (e ▸ z.prop)
  change polarBlock.symm z.val = p t
  rw [e]
  rcases d with rfl|rfl
  · exact p.source.symm
  exact p.target.symm

end Jones.Arborescent.Pillow.Geometry.Direct
