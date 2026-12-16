import ArborescentTopology.Warp
import ArborescentTopology.Swap

/-!
# The cyclic change of root for arbitrary subsets of the three-ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Three

private def pick := Function.surjInv page_onto

def move (t : I) (x : Model) : Model := page (warp t (pick x).1) (pick x).2

attribute [local irreducible] Ball.pt page side slice

theorem move_page (t s : I) (d : Diamond) : move t (page s d) = page (warp t s) d := by
  have h := page_eq.mp (show page (pick (page s d)).1 (pick (page s d)).2 =
    page s d from Function.rightInverse_surjInv page_onto _)
  rw [move, page_eq, warp_cycle]
  exact h

theorem move_continuous : Continuous (fun z : I × Model => move z.1 z.2) := by
  apply page_quotient.continuous_lift_prod_right
  simp only [move_page]
  have c : Continuous (fun z : I × I × Diamond => (warp z.1 z.2.1, z.2.2)) :=
    (warp_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  exact page_continuous.comp c

theorem move_bijective (t : I) : Function.Bijective (move t) := by
  constructor
  · intro x y
    obtain ⟨⟨s, d⟩, rfl⟩ := page_onto x
    obtain ⟨⟨u, e⟩, rfl⟩ := page_onto y
    rw [move_page, move_page, page_eq, page_eq, warp_cycle]
    exact id
  intro x
  obtain ⟨⟨s, d⟩, rfl⟩ := page_onto x
  obtain ⟨u, rfl⟩ := (warp_bijective t).surjective s
  exact ⟨page u d, move_page ..⟩

theorem move_balls (x : Ball) :
    move 1 (side false (embed false x)) = side false x ∧
    move 1 (side false (embed true x)) = side true (embed false x) ∧
    move 1 (side true x) = side true (embed true x) := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  simp only [embed_slice, ← page_scale, move_page, warp_end, resize_first,
    resize_middle, resize_last, and_self]

theorem sides (A B : Set Ball) : numerator A B = side false '' A ∪ side true '' B := by
  simp only [numerator, link, Set.image_image, side, ite_true, Bool.false_eq_true, ite_false]

theorem associate (A B C : Set Ball) :
    Ambient (numerator (join A B) C) (numerator A (join B C)) := by
  obtain ⟨H, e⟩ := Isotopy.of_compact move move_continuous move_bijective
  refine ⟨H, ?_, ?_⟩
  · intro x
    obtain ⟨⟨s, d⟩, rfl⟩ := page_onto x
    rw [e, move_page, warp_start]
  simp only [sides, join, Set.image_union, Set.image_image, e, (move_balls _).1,
    (move_balls _).2.1, (move_balls _).2.2, Set.union_assoc]

theorem cycle (A B C : Set Ball) :
    Ambient (numerator (join A B) C) (numerator (join B C) A) :=
  (associate A B C).trans (numerator_swap A _)

end Jones.Arborescent.Pillow.Geometry.SumBall
