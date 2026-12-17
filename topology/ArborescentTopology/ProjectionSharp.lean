import ArborescentTopology.SignedDimension

/-!
# Sharp crossing inequality for unrestricted projections of presented knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly Patch
open Screen Screen.Coloring Module

variable {K L : Set RoundThree} {n m : ℤ} {c : ℕ}

theorem BallFactors.ten (a : BallFactors K n) (P : Presentation K) :
    (crossings K : ℤ) = 10*n := by
  have := a.ten_lower (Screen.minimum P).1
  have := (a.minimum P).1
  have := (conway_projection P).2
  omega

theorem BallFactors.least (a : BallFactors K n) (P : Presentation K) :
    IsLeast {d : ℤ | ∃ c : ℕ, HasProjection K c ∧ d = c} (10*n) := by
  refine ⟨⟨_,(Screen.minimum P).1,(a.ten P).symm⟩,?_⟩
  rintro _ ⟨_,p,rfl⟩
  exact a.ten_lower p

theorem projection_sharp (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    HasProjection K (crossings K) ∧
    24*(crossings K:ℤ) ≤ 5*curvature P.coefficients ∧
    (24*(crossings K:ℤ) = 5*curvature P.coefficients ↔ ∃ n, BallFactors K n) ∧
    (¬Unknotted K → 48 ≤ curvature P.coefficients) := by
  obtain ⟨a,b,c,_⟩ := global_bound P h u
  refine ⟨a,b,⟨fun e => ((projection_equality P h u).mp e).1,?_⟩,c⟩
  rintro ⟨_,k⟩
  rw [k.ten P,(k.minimum P).2]
  ring

theorem projection_iff_signed (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    24*(crossings K:ℤ) = 5*curvature P.coefficients ↔ ∃ n, Sum235 K n :=
  (projection_sharp P h u).2.2.1.trans (exists_congr fun _ => ball_factors_iff P)

theorem projection_comparison (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      (48 * LMO.connected z ≤ (curvature P.coefficients : ℚ)) ∧
      ((curvature P.coefficients : ℚ) ≤ 288 * LMO.connected z) ∧
      ((curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔
        24*(crossings K:ℤ) = 5*curvature P.coefficients) ∧
      (∀ n, BallFactors K n → LMO.connected z = n ∧
        curvature P.coefficients = 48*n ∧ (crossings K:ℤ) = 10*n) := by
  obtain ⟨z,p,t,a,b,c,k⟩ := ball_comparison P h u ρ
  exact ⟨z,p,t,a,b,c.trans (projection_sharp P h u).2.2.1.symm,
    fun n f => ⟨(k n f).1,(k n f).2.1,f.ten P⟩⟩

end Jones.Arborescent.Pillow.Geometry.Direct
