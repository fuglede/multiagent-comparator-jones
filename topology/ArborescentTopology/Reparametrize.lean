import ArborescentTopology.TrefoilSurgery

/-!
# Changing a torus parameterization in a pair of sewn spaces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Graph

theorem reglue {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] [T2Space Z]
    (P : Branched.Ports Torus X Y) (S : Branched.Ports Torus X Z) (U : Y ≃ₜ Z)
    (F : Torus ≃ₜ Torus) (l : ∀ t, S.l (F t) = P.l t) (r : ∀ t, U (P.r t) = S.r (F t)) :
    Nonempty (P.Space ≃ₜ S.Space) := by
  have a : Joint P.l P.r S.left (S.right ∘ U) := by
    refine ⟨S.left_embedding,S.right_embedding.comp U.isEmbedding,?_⟩
    intro x y
    rw [Function.comp_apply,S.meet]
    constructor
    · rintro ⟨s,w,z⟩
      obtain ⟨t,rfl⟩ := F.surjective s
      exact ⟨t,w.trans (l t),U.injective (z.trans (r t).symm)⟩
    rintro ⟨t,rfl,rfl⟩
    exact ⟨F t,(l t).symm,r t⟩
  have s : Spans S.left (S.right ∘ U) := by
    intro z
    rcases S.sides z with b|⟨y,rfl⟩
    · exact .inl b
    obtain ⟨w,rfl⟩ := U.surjective y
    exact .inr ⟨w,rfl⟩
  obtain ⟨e,_⟩ := (ports P).equivalence a P.sides s
  exact ⟨e⟩

theorem surgery_equivalence {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    (C : TangleCover X A) (D : TangleCover Y B)
    (u : ∃ U : Y ≃ₜ Solid, ∀ t, U (D.port (seam t)) = wall (surgeryChart (preferredChart t))) :
    Nonempty ((filling C D).Space ≃ₜ (surgery C).Space) := by
  obtain ⟨U,h⟩ := u
  exact reglue (filling C D) (surgery C) U preferredChart
    (fun t => congrArg C.port (preferredChart.symm_apply_apply t)) h

end Jones.Arborescent.Pillow.Geometry.Direct
