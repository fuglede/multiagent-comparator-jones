import ArborescentTopology.SurgeryCover
import ArborescentTopology.SeriesIncompressible

/-!
# Three explicit unoriented models for tensor level one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Examples Holonomy

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}
    {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z}

theorem three_models (ρ : Marks) : HasTensorLevel W ρ 1 ↔
    Nonempty (trefoilSurgery.Space ≃ₜ W) ∨ ∃ b, Nonempty ((twoHands b false).Space ≃ₜ W) := by
  rw [level_models_iff]
  constructor
  · rintro (⟨b,⟨e⟩⟩|⟨b,c,⟨e⟩⟩)
    · obtain ⟨f⟩ := signed_surgery b
      exact .inl ⟨f.symm.trans e⟩
    cases c
    · exact .inr ⟨b,⟨e⟩⟩
    obtain ⟨f⟩ := hands_sign b true
    exact .inr ⟨!b,⟨f.trans e⟩⟩
  intro h
  rcases h with d|⟨b,t⟩
  · obtain ⟨e⟩ := d
    obtain ⟨f⟩ := surgery_cover
    exact .inl ⟨false,⟨f.trans e⟩⟩
  exact .inr ⟨b,false,t⟩

theorem two_hands_torus (b : Bool) : IncompressibleTorus (twoHands b false).Space := by
  cases b
  · exact splice_torus (n := 1) (p := 1) (by decide) (by decide)
  exact splice_torus (n := 1) (p := 0) (by decide) (by decide)

theorem tensor_alternatives (s : HasTensorLevel W ρ 1) :
    Nonempty (trefoilSurgery.Space ≃ₜ W) ∨ TrefoilSplice W 1 ∧ IncompressibleTorus W := by
  rcases (three_models ρ).mp s with h|⟨b,⟨e⟩⟩
  · exact .inl h
  exact .inr ⟨two_trefoils b false e,(two_hands_torus b).transport e⟩

theorem level_one_cover (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (t : Trace ρ P.left.raw P.right.raw p) (h : LMO.connected z = 1) :
    Nonempty (trefoilSurgery.Space ≃ₜ W) ∨ TrefoilSplice W 1 ∧ IncompressibleTorus W :=
  tensor_alternatives ((level_models_iff ρ).mpr (level_presented P d j t h))

end Jones.Arborescent.Pillow.Geometry.Direct
