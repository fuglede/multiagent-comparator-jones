import ArborescentTopology.LongArc
import ArborescentTopology.SlideRule

/-!
# The two cuts at the vertical tangle

Identify the link obtained by capping either side and give both
isotopies for cutting and reassembling the pair of closed tangles.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Raw (Expr)
open Raw.Moves Ball SumBall

open unitInterval
open Patch (half)

attribute [local irreducible] Ball.pt slice embed

theorem join_associate (A B C : Set Ball) :
    Relative (join (join A B) C) (join A (join B C)) := by
  have k : Continuous resize := by
    apply Continuous.subtype_mk
    fun_prop
  obtain ⟨H, f, u⟩ := retime resize k resize_strict.injective
    ((warp_end 0).symm.trans (warp_zero 1)) ((warp_end 1).symm.trans (warp_one 1))
  have e (x : Ball) : H (embed false (embed false x)) = embed false x ∧
      H (embed false (embed true x)) = embed true (embed false x) ∧
      H (embed true x) = embed true (embed true x) := by
    obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
    simp only [embed_slice, u, resize_first, resize_middle, resize_last, and_self]
  apply Relative.of_fixed H f
  simp only [join, Set.image_union, Set.image_image, (e _).1, (e _).2.1, (e _).2.2, Set.union_assoc]

theorem four_balls (A B L R : Set Ball) :
    Ambient (numerator (join A B) (join L R)) (numerator (join B L) (join R A)) :=
  (associate A B _).trans ((numerator_relative (Relative.refl A) (join_associate B L R).symm).trans
    ((numerator_swap A _).trans (associate (join B L) R A)))

theorem cap_link (A : Set Ball) :
    Ambient (numerator A (slope ⟨0, 1⟩)) (link (join A (cap half)) rays) := by
  have e : mirror '' (mirror '' cap half) = cap half := by
    have k (x : Ball) : mirror (mirror x) = x := by
      obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
      rw [coneMap_pt, coneMap_pt]
      exact congrArg (pt r) (reflection_twice _)
    rw [Set.image_image]
    simp only [k, Set.image_id']
  rw [vertical_join]
  refine (associate A _ _).symm.trans ?_
  change Ambient (link _ (mirror '' (mirror '' cap half))) _
  rw [e]
  exact link_relative (Relative.refl _) cap_rays

theorem replace_arc (A B : Set Ball) (h : Relative (join B (cap half)) rays) :
    Ambient (numerator (join A B) (slope ⟨0, 1⟩)) (numerator A (slope ⟨0, 1⟩)) := by
  rw [vertical_join]
  exact (four_balls A B _ _).trans
    ((numerator_relative (h.trans cap_rays.symm) (Relative.refl _)).trans
      ((associate _ _ A).symm.trans (numerator_swap _ A)))

theorem vertical_placed (C : Set Ball) : Placed join Vt C ↔ C = slope ⟨0, 1⟩ := by
  rw [Placed.rational_iff (x := Vt) trivial]
  have p : V.Projective Vt.vec ⟨0, 1⟩ := Or.inr rfl
  rw [slope_sign p]

theorem cut_at_vertical {x : Expr} {A : Set Ball} (h : AllClosures join x Vt)
    (a : Placed join x A) :
    StandardNear (join A (cap half)) poles ∧ Unknotted (round '' link (join A (cap half)) rays) :=
  ⟨long_ends (placed_collared a), ((cap_link A).symm.transport round).trans
    (h A _ a ((vertical_placed _).mpr rfl))⟩

end Jones.Arborescent.Pillow.Geometry.Three
