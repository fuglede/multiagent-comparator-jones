import ArborescentTopology.BallSum

/-!
# Realizing the equality and stability decompositions by connected sums of knot pairs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

inductive BallFactors : Set RoundThree → ℤ → Prop
  | empty {K : Set RoundThree} (a : Unknotted K) : BallFactors K 0
  | single {K : Set RoundThree} (a : Factor K) : BallFactors K 1
  | pair {K L M : Set RoundThree} {i j : ℤ} (s : BallSum K L M) (l : BallFactors L i) (r : BallFactors M j) :
      BallFactors K (i+j)

theorem ball_factors (h : Sum235 K n) (c : IsCircle K) : BallFactors K n := by
  induction h with
  | empty a => exact .empty a
  | single a => exact .single a
  | cut a b m _ _ l r =>
    have u := vertical_ball_sum a b m c
    exact .pair u (l u.geometric.2.1) (r u.geometric.2.2)

inductive BallRemoval : Set RoundThree → Set RoundThree → ℤ → Prop
  | keep {K J : Set RoundThree} (a : Ambient K J) : BallRemoval K J 0
  | discard {K J : Set RoundThree} (a : Factor K) (u : Unknotted J) : BallRemoval K J 1
  | pair {K L M J U V : Set RoundThree} {i j : ℤ} (h : BallSum K L M) (k : BallSum J U V)
      (l : BallRemoval L U i) (r : BallRemoval M V j) : BallRemoval K J (i+j)

theorem ball_removal (h : Trimming.Trim K J n) (c : IsCircle K) (k : IsCircle J) :
    BallRemoval K J n := by
  induction h with
  | keep a => exact .keep a
  | discard a u => exact .discard a u
  | pair a b _ _ l r =>
    have u := ball_sum_of_cut a c
    have v := ball_sum_of_cut b k
    exact .pair u v (l u.geometric.2.1 v.geometric.2.1) (r u.geometric.2.2 v.geometric.2.2)

theorem ball_stability (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ s, ∃ p : Picture s, Trace ρ P.left.raw P.right.raw p ∧
      s.score.curvature = curvature P.coefficients ∧
      LMO.connected s = (s.score.level:Rat) ∧
      ∃ J, BallRemoval K J (sphericalCount s) ∧ Clean K J s (curvature P.coefficients) := by
  obtain ⟨s,p,t,k,e,J,q⟩ := complete_stability P h u ρ
  exact ⟨s,p,t,k,e,J,ball_removal q.cuts (P.isKnot h) q.circle,q⟩

theorem ball_equality (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ s, ∃ p : Picture s, Trace ρ P.left.raw P.right.raw p ∧
      LMO.connected s = (s.score.level:Rat) ∧
      (24*(Screen.crossings K:ℤ) = 5*curvature P.coefficients ∨
        curvature P.coefficients = 48*s.score.level →
        BallFactors K s.score.level ∧ curvature P.coefficients = 48*s.score.level ∧
        (Screen.crossings K:ℤ) ≤ 10*s.score.level) := by
  obtain ⟨s,p,v,_,e,_,_,r,_,_,_,b,_,j,t,_⟩ :=
    Screen.reduction_bound P h u ρ ⟨0,0⟩ ⟨0,0⟩
  refine ⟨s,p,v,e,fun a => ?_⟩
  have z := a.elim t r.mp
  exact ⟨ball_factors (sharp_diagram P v z) (P.isKnot h),r.mpr z,by have := r.mpr z;omega⟩

end Jones.Arborescent.Pillow.Geometry.Direct
