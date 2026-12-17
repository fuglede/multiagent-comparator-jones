import ArborescentTopology.RepresentationCounts

/-!
# A cover-group recognition criterion under vertical cuts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Reduced

def AllRecognize (K : Set RoundThree) (P : Prop) (n : ℕ) :=
  ∀ {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}, BranchMap r τ K → Standard τ → Recognizes W P n

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}
    {x y : Expr} {A B : Set Ball} {P Q : Prop} {m n : ℕ}

theorem filling_paths {U : Piece A} {V : Piece B}
    (p : LocalExtension U.X) (q : LocalExtension V.X) :
    PathConnectedSpace (filling U.cover V.cover).Space := by
  have := filling_connected U.cover V.cover
  have := (cover_extension (filling_match U.cover V.cover) p q torus_extension).local_paths
  exact PathConnectedSpace.of_locallyPathConnectedSpace

theorem recognize_trivial (h : Unknotted K) : AllRecognize K True 0 := by
  intro X _ _ _ _ _ d j
  have := Graph.simple_of_round (Comparison.sphere_of_unknot d j h)
  exact Recognizes.simple

theorem recognize_factor (h : Factor K) : AllRecognize K True 1 := by
  intro X _ _ _ _ _ d j
  obtain ⟨e⟩ := factor_surgery d j h
  constructor
  · refine iff_true_intro fun x => ?_
    obtain ⟨f⟩ := (surgery_group e x).1
    exact (finite_restrictions Five.Group5).sub f.toMonoidHom f.injective
  intro _ x
  obtain ⟨f⟩ := (surgery_group e x).1
  rw [pow_one]
  exact hom_count f

theorem recognize_join {U : Piece A} {V : Piece B}
    (a : Axial U.cover) (b : Axial V.cover)
    (s : LocalExtension U.X) (t : LocalExtension V.X)
    (f : AllRecognize (closeCap A) P m) (g : AllRecognize (closeCap B) Q n)
    (h : Ambient K (closeCap (join A B))) : AllRecognize K (P ∧ Q) (m+n) := by
  intro X _ _ _ _ _ d j
  obtain ⟨F,k⟩ := axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  let L : Piece (Ball.slope ⟨0,1⟩) := ⟨Solid,F.cover⟩
  let T := U.sum V
  have J := (a.sum b).close k
  obtain ⟨_,u,_⟩ := presented_cover T.cover F.cover h
  obtain ⟨e,_⟩ := Comparison.unique d u j J
  have : PathConnectedSpace (filling U.cover F.cover).Space :=
    filling_paths (U := U) (V := L) s solid_extension
  have : PathConnectedSpace (filling V.cover F.cover).Space :=
    filling_paths (U := V) (V := L) t solid_extension
  have : PathConnectedSpace (filling (horizontal_sum U.cover V.cover) F.cover).Space :=
    filling_paths (U := T) (V := L) (extend_sum (U := U) (Q := V) s t) solid_extension
  obtain ⟨i⟩ := vertical_product s t U.cover V.cover F
  have l := f (round_cover U.cover F.cover) (a.close k)
  have r := g (round_cover V.cover F.cover) (b.close k)
  exact (Recognizes.join i l r).move e

theorem recognize_split (a : Placed join x A) (b : Placed join y B)
    (f : AllRecognize (closeCap A) P m) (g : AllRecognize (closeCap B) Q n)
    (h : Ambient K (closeCap (join A B))) : AllRecognize K (P ∧ Q) (m+n) := by
  obtain ⟨U,p⟩ := prepare a
  obtain ⟨V,q⟩ := prepare b
  exact recognize_join (U := U) (V := V) p.axial q.axial p.localExt q.localExt f g h

end Jones.Arborescent.Pillow.Geometry.Direct
