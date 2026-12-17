import ArborescentTopology.LiftedSum

/-!
# Equality and the number of spherical factors for sums in arbitrary collared ball charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem BallSum.covers (h : BallSum K L M) (d : BranchMap r τ K) (j : Standard τ)
    (l : LocalExtension W) : AdmissibleCover L ∧ AdmissibleCover M := by
  obtain ⟨_,u,v⟩ := h.geometric
  exact (ball_lift h d j l).covers u.connected.nonempty v.connected.nonempty

theorem BallFactors.group (h : BallFactors K n) (d : BranchMap r τ K)
    (j : Standard τ) (l : LocalExtension W) (w : W) :
    FiveProduct (FundamentalGroup W w) n := by
  induction h generalizing W with
  | empty a => exact (product_empty a).group d j w
  | single a => exact (product_single a).group d j w
  | pair h _ _ left right =>
    obtain ⟨⟨X,_,_,_,_,_,p,i,s,x⟩,⟨Y,_,_,_,_,_,q,u,t,y⟩⟩ := h.covers d j l
    obtain ⟨a⟩ := x.nonempty
    obtain ⟨b⟩ := y.nonempty
    obtain ⟨_,⟨J⟩⟩ := ball_product h d j l p i q u a b w
    exact .join J (left p i s a) (right q u t b)

theorem ball_factors_iff (P : Presentation K) : BallFactors K n ↔ Sum235 K n := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  exact ⟨fun h => (sum_group_iff P d j x).mpr (h.group d j (closure_extension P) x),
    fun h => ball_factors h (sum_diagram P h).1⟩

theorem ball_comparison (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      (48 * LMO.connected z ≤ (curvature P.coefficients : ℚ)) ∧
      ((curvature P.coefficients : ℚ) ≤ 288 * LMO.connected z) ∧
      ((curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔ ∃ n, BallFactors K n) ∧
      (∀ n, BallFactors K n → LMO.connected z = n ∧ curvature P.coefficients = 48*n ∧
        (Screen.crossings K:ℤ) ≤ 10*n) := by
  obtain ⟨z,p,t,a,b,c,k⟩ := sum_comparison P h u ρ
  refine ⟨z,p,t,a,b,c.trans (exists_congr fun _ => (ball_factors_iff P).symm),fun n f => ?_⟩
  have v := (ball_factors_iff P).mp f
  exact ⟨(k n v).1,(k n v).2,(sum_diagram P v).2.2.2.1⟩

theorem BallSum.simple (h : BallSum K L M) (d : BranchMap r τ K) (j : Standard τ)
    (l : LocalExtension W) (f : FixedLoops W) : HasSimpleCover L ∨ HasSimpleCover M := by
  obtain ⟨⟨X,_,_,_,_,_,p,i,_,x⟩,⟨Y,_,_,_,_,_,q,u,_,y⟩⟩ := h.covers d j l
  obtain ⟨a⟩ := x.nonempty
  obtain ⟨b⟩ := y.nonempty
  have := Comparison.path_of_cover d l h.1.connected.nonempty
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  obtain ⟨_,⟨J⟩⟩ := ball_product h d j l p i q u a b w
  rcases Reduced.FixesFactor.indecomposable (f w) J with r|r
  · exact .inl ⟨_,_,inferInstance,inferInstance,_,_,p,i,simple_at r⟩
  exact .inr ⟨_,_,inferInstance,inferInstance,_,_,q,u,simple_at r⟩

end Jones.Arborescent.Pillow.Geometry.Direct
