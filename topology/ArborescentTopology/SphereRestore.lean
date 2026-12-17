import ArborescentTopology.SphereSumGroup

/-!
# Capping the lifted separating sphere by the two diameter covers
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

variable {C D : Set Ball} (a : Bridge r τ d) (k : BranchMap r τ (halves A B))

theorem reference_edge (l : d < 1) (i : Bool) (z : Boundary) :
    diameter_half i (pt 1 z) = (reference l).edge i z := by
  apply Subtype.ext
  change radialSide i (pt 1 z) = median z
  cases i
  · rfl
  exact side_eq.mpr (hemi_wall _).symm

theorem restore_chart {X U V : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace V]
    {l : Boundary → U} {m : Boundary → V} {f : U → X} {g : V → X}
    (j : Joint l m f g) (s : Spans f g) (e : Ball ≃ₜ V) (w : ∀ z, e (pt 1 z) = m z) :
    Restored l X := by
  refine ⟨f,g ∘ e,⟨j.left,j.right.comp e.isEmbedding,?_⟩,?_⟩
  · intro x y
    rw [Function.comp_apply,j.meet]
    exact exists_congr fun z => and_congr_right fun _ => by rw [← w,e.injective.eq_iff]
  intro x
  rcases s x with h|⟨y,rfl⟩
  · exact .inl h
  exact .inr ⟨e.symm y,congrArg g (e.apply_symm_apply y)⟩

theorem radial_edge : StandardNear rays poles := ⟨0,zero_lt_one,fun _ u => rays_pt u.ne'⟩

theorem left_piece (a : StandardNear A poles) (b : StandardNear B poles) (x : Ball) :
    hemi false x ∈ halves A B ↔ x ∈ A := by
  refine ⟨?_,fun h => .inl ⟨_,h,rfl⟩⟩
  rintro (⟨y,t,e⟩|⟨y,t,e⟩)
  · exact (hemi_eq.mp e).1 ▸ t
  obtain ⟨rfl,u⟩ := hemi_eq.mp e
  have v := (mem_edge _).mpr (u.resolve_left (by decide))
  exact ((rim_pair a _).mpr ((rim_pair b _).mp ⟨v,t⟩)).2

theorem right_piece (a : StandardNear A poles) (b : StandardNear B poles) (x : Ball) :
    hemi true x ∈ halves A B ↔ x ∈ B := by
  refine ⟨?_,fun h => .inr ⟨_,h,rfl⟩⟩
  rintro (⟨y,t,e⟩|⟨y,t,e⟩)
  · obtain ⟨rfl,u⟩ := hemi_eq.mp e
    have v := (mem_edge _).mpr (u.resolve_left (by decide))
    exact ((rim_pair b _).mpr ((rim_pair a _).mp ⟨v,t⟩)).2
  exact (hemi_eq.mp e).1 ▸ t

theorem restore_halves [CompactSpace W] {W' : Type} [TopologicalSpace W'] [CompactSpace W']
    {r' : W' → RoundThree} {τ' : W' → W'} (b : Bridge r' τ' d)
    (l : BranchMap r' τ' (halves C D)) (p : StandardNear A poles) (q : StandardNear B poles)
    (u : StandardNear C poles) (v : StandardNear D poles) :
    BranchMap (crossedMap a b) (crossedDeck a b k l) (halves A D) := by
  apply crossed_branch
  · rintro _ ⟨x,rfl⟩
    rw [left_piece p q,left_piece p v]
  rintro _ ⟨x,rfl⟩
  rw [right_piece u v,right_piece p v]

variable [T2Space W] [CompactSpace W]

include k in
theorem restore_first :
    Restored (a.edge false) (crossingSphere a (reference a.bound)).Space := by
  have := side_compact k false
  have := side_compact surface_cover true
  let P := crossingSphere a (reference a.bound)
  exact restore_chart (ports P) P.sides (diameter_half true) (reference_edge a.bound true)

include k in
theorem restore_second :
    Restored (a.edge true) (crossingSphere (reference a.bound) a).Space := by
  have := side_compact k true
  have := side_compact surface_cover false
  let P := crossingSphere (reference a.bound) a
  exact restore_chart (ports P).exchange (Spans.exchange P.sides) (diameter_half false)
    (reference_edge a.bound false)

end Jones.Arborescent.Pillow.Geometry.Comparison
