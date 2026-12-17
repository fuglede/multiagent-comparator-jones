import ArborescentTopology.HalfTube

/-!
# Knot pairs obtained by deleting a ball meeting the knot in a diameter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch

variable {W U X : Type} [TopologicalSpace W] [TopologicalSpace U] [TopologicalSpace X]
    {i : Torus → X}

/-- A sphere and a proper arc with specified coordinates on the two ends. -/
structure Punctured (W : Type) [TopologicalSpace W] where
  edge : Shell → W
  sphere : IsEmbedding edge
  strand : I → W
  arc : IsEmbedding strand
  proper : ∀ z s, edge z = strand s ↔ z.val = axis s

/-- Attaching the round ball with a straight diameter gives the specified
knot in the round sphere. See `blockBall`, `ball_skin`, `ball_axis`. -/
def Restores (P : Punctured W) (K : Set RoundThree) :=
  ∃ (f : W → RoundThree) (g : Block → RoundThree), Joint P.edge Subtype.val f g ∧
    Spans f g ∧ K = Set.range (f ∘ P.strand) ∪ Set.range (g ∘ axis)

/-- Remove one such open ball from each pair. The two retained spaces
are embedded in the resulting sphere, with their full common
two-sphere and the concatenated knot specified. -/
def KnotSum (K L M : Set RoundThree) :=
  ∃ (W U : Type) (_ : TopologicalSpace W) (_ : TopologicalSpace U)
    (P : Punctured W) (Q : Punctured U) (f : W → RoundThree) (g : U → RoundThree),
    Restores P L ∧ Restores Q M ∧ Joint P.edge Q.edge f g ∧ Spans f g ∧
    K = Set.range (f ∘ P.strand) ∪ Set.range (g ∘ Q.strand)

theorem axis_embedding : IsEmbedding axis :=
  ((continuous_const.prodMk continuous_id : Continuous axis).isClosedEmbedding
    fun _ _ e => congrArg Prod.snd e).isEmbedding

theorem axis_skin (s : I) : Skin (axis s) ↔ EndPoint s := by
  change SumBall.norm central.val = 1 ∨ EndPoint s ↔ _
  norm_num [central,SumBall.norm]

namespace Realization

variable (E : Realization i verticalChart)

def ball (b : Bool) : Block → RoundThree := E.tube ∘ slab b

theorem ball_embedding (b : Bool) : IsEmbedding (E.ball b) :=
  E.joint.right.comp (slab_embedding b)

theorem meet_balls (b : Bool) (z w : Block) :
    E.ball b z = E.ball (!b) w ↔ z = w ∧ EndPoint z.2 :=
  E.joint.right.injective.eq_iff.trans (slab_meet b z w)

theorem arc_pair (b : Bool) :
    E.knot = Set.range (E.ball b ∘ axis) ∪ Set.range (E.ball (!b) ∘ axis) := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    rcases slab_span b (core a) with ⟨⟨d,s⟩,e⟩|⟨⟨d,s⟩,e⟩
    · exact .inl ⟨s,congrArg (fun w => E.tube (core w)) (Prod.mk.inj e).2⟩
    exact .inr ⟨s,congrArg (fun w => E.tube (core w)) (Prod.mk.inj e).2⟩
  rintro (⟨s,rfl⟩|⟨s,rfl⟩) <;> exact ⟨_,rfl⟩

theorem ball_joint (b : Bool) :
    Joint (i ∘ belt b) side E.outside (E.ball b) := by
  refine ⟨E.joint.left,E.ball_embedding b,?_⟩
  intro x z
  rw [ball,Function.comp_apply,E.joint.meet]
  constructor
  · rintro ⟨t,rfl,h⟩
    have e : z.1 = rim (verticalChart t).1 := congrArg Prod.fst h
    let v : Tube := (z.2,(verticalChart t).1)
    have d : z = side v := Prod.ext e rfl
    have u : belt b v = t := verticalChart.injective (wall_embedding.injective
      ((slab_side _ _).symm.trans ((congrArg _ d.symm).trans h)))
    exact ⟨v,congrArg i u.symm,d⟩
  rintro ⟨v,rfl,rfl⟩
  exact ⟨_,rfl,slab_side _ _⟩

theorem join_ball (b : Bool) (v : Tube) :
    E.outside (i (belt b v)) = E.ball b (side v) :=
  (E.ball_joint b).touch v

end Realization

end Jones.Arborescent.Pillow.Geometry.Direct
