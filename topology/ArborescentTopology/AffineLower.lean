import ArborescentTopology.AffineObstruction

/-!
# A crossing lower bound from the affine representation and the branched double
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly Patch
open Screen Screen.Vertical Module

variable {K L : Set RoundThree} {n m : ℤ} {c : ℕ}
    {E : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    {T : E ≃ₗ[ℚ] E}

theorem KnotCounts.affine_lower (a : KnotCounts K n m) (v : 0 < n)
    (b : Represents K T) (p : HasProjection K c) :
    (finrank ℚ E : ℤ) + 2*n ≤ c := by
  have t := a.projection_lower v p
  obtain ⟨L,h,P⟩ := p
  obtain ⟨Q,_,_,_,i,_⟩ := a.ambient h
  obtain ⟨e⟩ := Q.isKnot i
  obtain ⟨D⟩ := P.list
  have l : 0 < c := by omega
  obtain ⟨π,j⟩ := D.order e l
  have := a.seifert v h P j
  have := (b.ambient h).bound P l j
  omega

theorem BallFactors.affine_lower (a : BallFactors K n) (P : Presentation K)
    (v : 0 < n) (b : Represents K T) :
    (finrank ℚ E : ℤ) + 2*n ≤ crossings K :=
  (a.counts P).affine_lower v b (Screen.minimum P).1

theorem BallFactors.affine_sharp (a : BallFactors K n) (P : Presentation K)
    (v : 0 < n) (b : Represents K T) (d : 8*n ≤ (finrank ℚ E : ℤ)) :
    (crossings K : ℤ) = 10*n ∧ 24*(crossings K : ℤ) = 5*curvature P.coefficients := by
  have := a.affine_lower P v b
  have := (conway_projection P).2
  obtain ⟨_,_⟩ := a.minimum P
  omega

end Jones.Arborescent.Pillow.Geometry.Direct
