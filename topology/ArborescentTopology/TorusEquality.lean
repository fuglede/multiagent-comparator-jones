import ArborescentTopology.Torus235

/-!
# Sharpness in terms of actual sums of torus knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly Screen

/-- Either handedness is allowed at every leaf. The intermediate knots
and the knots at the leaves need no Conway presentation. -/
inductive TorusSums : Set RoundThree → ℤ → Prop
  | empty {K} (a : Unknotted K) : TorusSums K 0
  | single {K} (a : TorusKnot K 3 5) : TorusSums K 1
  | pair {K L M i j} (a : BallSum K L M) (l : TorusSums L i) (r : TorusSums M j) :
      TorusSums K (i+j)

variable {K : Set RoundThree} {n : ℤ} {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem BallFactors.torus (a : BallFactors K n) : TorusSums K n := by
  induction a with
  | empty h => exact .empty h
  | single h => exact .single (factor_torus h)
  | pair a _ _ l r => exact .pair a l r

theorem TorusSums.group (a : TorusSums K n) (d : BranchMap r τ K) (j : Standard τ) (w : W) :
    FiveProduct (FundamentalGroup W w) n := by
  induction a generalizing W with
  | empty h => exact (product_empty h).group d j w
  | single h =>
    obtain ⟨e⟩ := torus_surgery d j h
    obtain ⟨g⟩ := (surgery_group e w).1
    exact .single g
  | pair h _ _ left right =>
    have l := j.extension d
    obtain ⟨⟨X,_,_,_,_,_,p,i,_,x⟩,⟨Y,_,_,_,_,_,q,u,_,y⟩⟩ := h.covers d j l
    obtain ⟨a⟩ := x.nonempty
    obtain ⟨b⟩ := y.nonempty
    obtain ⟨_,⟨J⟩⟩ := Comparison.ball_product h d j l p i q u a b w
    exact .join J (left p i a) (right q u b)

theorem torus_sums_iff (P : Presentation K) : TorusSums K n ↔ BallFactors K n := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  exact ⟨fun h => (ball_factors_iff P).mpr ((sum_group_iff P d j x).mpr (h.group d j x)),
    BallFactors.torus⟩

theorem torus_sharp (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    HasProjection K (crossings K) ∧
    24*(crossings K:ℤ) ≤ 5*curvature P.coefficients ∧
    (24*(crossings K:ℤ) = 5*curvature P.coefficients ↔ ∃ n, TorusSums K n) ∧
    (¬Unknotted K → 48 ≤ curvature P.coefficients) := by
  obtain ⟨a,b,c,k⟩ := projection_sharp P h u
  exact ⟨a,b,c.trans (exists_congr fun _ => (torus_sums_iff P).symm),k⟩

theorem torus_comparison (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      (48 * LMO.connected z ≤ (curvature P.coefficients : ℚ)) ∧
      ((curvature P.coefficients : ℚ) ≤ 288 * LMO.connected z) ∧
      ((curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔ ∃ n, TorusSums K n) ∧
      (∀ n, TorusSums K n → LMO.connected z = n ∧
        curvature P.coefficients = 48*n ∧ (crossings K:ℤ) = 10*n) := by
  obtain ⟨z,p,t,a,b,c,k⟩ := projection_comparison P h u ρ
  exact ⟨z,p,t,a,b,c.trans (torus_sharp P h u).2.2.1,fun n f => k n ((torus_sums_iff P).mp f)⟩

end Jones.Arborescent.Pillow.Geometry.Direct
