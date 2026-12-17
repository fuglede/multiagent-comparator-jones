import ArborescentTopology.SurgeryGroup

/-!
# The spherical and toroidal alternatives at tensor level one are disjoint
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {ρ : Marks}

theorem gap_surgery (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (a : curvature P.coefficients = 48)
    (d : BranchMap r τ K) (j : Standard τ) :
    Nonempty (W ≃ₜ trefoilSurgery.Space) ∧ ∀ x : W,
      Nonempty (FundamentalGroup W x ≃* Five.Group5) ∧ Nat.card (FundamentalGroup W x) = 120 := by
  obtain ⟨e⟩ := factor_surgery d j (Extremal.first_gap P h u a)
  exact ⟨⟨e⟩,surgery_group e⟩

theorem level_paths (h : HasTensorLevel W ρ 1) : PathConnectedSpace W := by
  rcases (three_models ρ).mp h with d|⟨b,⟨e⟩⟩
  · obtain ⟨e⟩ := d
    obtain ⟨f⟩ := surgery_cover
    have := triple_paths
    exact (f.trans e).surjective.pathConnectedSpace (f.trans e).continuous
  have a : ConnectedSpace (twoHands b false).Space := filling_connected _ _
  obtain ⟨p,_⟩ := left_data (Examples.single b)
  obtain ⟨q,_⟩ := right_data
  have j : LocallyPathConnectedSpace (twoHands b false).Space :=
    (cover_extension (filling_match _ _) (profile p).2 (profile q).2 torus_extension).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (twoHands b false).Space)
  exact e.surjective.pathConnectedSpace e.continuous

theorem finite_at_one (h : HasTensorLevel W ρ 1) (x : W) :
    Finite (FundamentalGroup W x) ↔ Nonempty (W ≃ₜ trefoilSurgery.Space) := by
  constructor
  · intro j
    rcases tensor_alternatives h with d|⟨_,i⟩
    · obtain ⟨e⟩ := d
      exact ⟨e.symm⟩
    have := level_paths h
    exact (j.not_infinite (i.infinite x)).elim
  rintro ⟨e⟩
  obtain ⟨f⟩ := (surgery_group e x).1
  exact Finite.of_injective _ f.injective

theorem toroidal_at_one (h : HasTensorLevel W ρ 1) (x : W) :
    Infinite (FundamentalGroup W x) ↔ IncompressibleTorus W ∧ TrefoilSplice W 1 := by
  have := level_paths h
  constructor
  · intro j
    rcases tensor_alternatives h with d|⟨t,i⟩
    · obtain ⟨e⟩ := d
      exact (j.not_finite ((finite_at_one h x).mpr ⟨e.symm⟩)).elim
    exact ⟨i,t⟩
  exact fun a => a.1.infinite x

theorem surgery_not_splice (b c : Bool) :
    IsEmpty (trefoilSurgery.Space ≃ₜ (twoHands b c).Space) := by
  have h := hands_tensor b c (Homeomorph.refl _) (fun _ => ⟨0,0⟩)
  have := level_paths h
  have t : IncompressibleTorus (twoHands b c).Space := by
    cases c
    · exact two_hands_torus b
    obtain ⟨f⟩ := hands_sign b true
    exact (two_hands_torus (!b)).transport f
  obtain ⟨x⟩ := (inferInstance : Nonempty (twoHands b c).Space)
  exact ⟨fun e => (t.infinite x).not_finite ((finite_at_one h x).mpr ⟨e.symm⟩)⟩

end Jones.Arborescent.Pillow.Geometry.Direct
