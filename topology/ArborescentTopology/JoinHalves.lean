import ArborescentTopology.RestoreBall

/-!
# The overlaps between the two exteriors and both halves of a common filling tube
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}
    (G : Realization (horizontal_sum C D).port verticalChart)

namespace Realization

def first := G.outside ∘ (attachments C D).left
def second := G.outside ∘ (attachments C D).right

theorem two_exteriors :
    Joint (C.port ∘ belt true) (D.port ∘ belt false) G.first G.second := by
  let H := attachments C D
  refine ⟨G.joint.left.comp H.left_embedding,G.joint.left.comp H.right_embedding,?_⟩
  intro x y
  exact G.joint.left.injective.eq_iff.trans H.meet

theorem first_ball :
    Joint (C.port ∘ belt false) side G.first (G.ball false) := by
  refine ⟨G.two_exteriors.left,G.ball_embedding _,?_⟩
  intro x y
  rw [first,Function.comp_apply,(G.ball_joint false).meet]
  change (∃ v, _ = outer C D (belt false v) ∧ _) ↔ _
  simp only [outer_left,(attachments C D).left_embedding.injective.eq_iff,Function.comp_apply]

theorem second_ball :
    Joint (D.port ∘ belt true) side G.second (G.ball true) := by
  refine ⟨G.two_exteriors.right,G.ball_embedding _,?_⟩
  intro x y
  rw [second,Function.comp_apply,(G.ball_joint true).meet]
  change (∃ v, _ = outer C D (belt true v) ∧ _) ↔ _
  simp only [outer_right,(attachments C D).right_embedding.injective.eq_iff,Function.comp_apply]

theorem cross_first {x : X} {z : Block} (h : G.first x = G.ball true z) :
    ∃ v, x = C.port (belt true v) ∧ z = side v ∧ EndPoint v.1 := by
  obtain ⟨v,u,rfl⟩ := ((G.ball_joint true).meet _ _).mp h
  change _ = outer C D (belt true v) at u
  rw [outer_right] at u
  obtain ⟨w,rfl,e⟩ := (attachments C D).meet.mp u
  have k := D.embedding.injective e
  obtain rfl := belt_inj k
  exact ⟨_,rfl,rfl,(belt_end true _).mp k⟩

theorem cross_second {y : Y} {z : Block} (h : G.second y = G.ball false z) :
    ∃ v, y = D.port (belt false v) ∧ z = side v ∧ EndPoint v.1 := by
  obtain ⟨v,u,rfl⟩ := ((G.ball_joint false).meet _ _).mp h
  change _ = outer C D (belt false v) at u
  rw [outer_left] at u
  obtain ⟨w,e,rfl⟩ := (attachments C D).meet.mp u.symm
  have k := C.embedding.injective e
  obtain rfl := belt_inj k
  exact ⟨_,rfl,rfl,(belt_end false _).mp k⟩

theorem pieces (p : RoundThree) :
    ((∃ x, G.first x = p) ∨ ∃ z, G.ball false z = p) ∨
    ((∃ y, G.second y = p) ∨ ∃ z, G.ball true z = p) := by
  rcases G.covers p with ⟨w,rfl⟩|⟨u,rfl⟩
  · rcases (attachments C D).sides w with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl (.inl ⟨x,rfl⟩)
    exact .inr (.inl ⟨y,rfl⟩)
  rcases slab_span false u with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact .inl (.inr ⟨z,rfl⟩)
  exact .inr (.inr ⟨z,rfl⟩)

end Realization

end Jones.Arborescent.Pillow.Geometry.Direct
