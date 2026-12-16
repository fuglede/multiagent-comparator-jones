import ArborescentTopology.Pruned

/-!
# Global projection bound below curvature 96 and for knots with no nontrivial vertical decomposition
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Raw (Marks Expr Trace)
open Raw.Laurent
open Three Redraw Assembly Jones.Arborescent.Tree

def Cut (K : Set RoundThree) :=
  ∃ A B, Collared A ∧ Collared B ∧
    Ambient K (Three.round '' capClose (join A B)) ∧
    ¬Trivial (capClose A) ∧ ¬Trivial (capClose B)

variable {K : Set RoundThree}

theorem Plan.alternative {S : Set Model} {n l : ℤ} (w : Plan S n l)
    (e : Ambient K (Three.round '' S)) :
    (crossings K : ℤ) ≤ n ∨ (2 ≤ l ∧ Cut K) := by
  cases w with
  | leaf d k =>
    obtain ⟨_,_,_,p⟩ := closed_bound d e
    exact Or.inl (p.trans k)
  | split a b f x y p q u v c h =>
    exact Or.inr ⟨by omega, _, _, a, b, e.trans (f.transport Three.round), x, y⟩

theorem projection_plan (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) (s t : V) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      z.score.curvature = curvature P.coefficients ∧
      LMO.connected z = (z.score.level:Rat) ∧
      48*z.score.level ≤ curvature P.coefficients ∧
      curvature P.coefficients ≤ 288*z.score.level ∧
      ∃ c, p.Words s t c ∧ Plan (numerator P.left.realize P.right.realize) c z.score.level ∧
        2*c ≤ 63*z.score.level ∧ 24*c ≤ 5*curvature P.coefficients ∧
        (24*c = 5*curvature P.coefficients → Connector.sharp z) := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  have f := Diagram.oriented_represents _ _ (P.single h)
  obtain ⟨z,p,v,k,e,_,g,i,_,_,_,_,_,c,w,_,_,m,j,t',_⟩ := Raw.main f u ρ s t
  exact ⟨z,p,v,k,e,g,i,c,w,(prune v a b w).extend (numerator_relative l r).symm
    le_rfl le_rfl,m,j,t'⟩

theorem first_bound (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    (∃ z, ∃ p : Picture z, Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
      z.score.curvature = curvature P.coefficients ∧
      LMO.connected z = (z.score.level:Rat) ∧
      2*(crossings K : ℤ) ≤ 63*z.score.level ∧ 24*(crossings K : ℤ) ≤ 5*curvature P.coefficients ∧
      (24*(crossings K : ℤ) = 5*curvature P.coefficients → Connector.sharp z)) ∨
    (96 ≤ curvature P.coefficients ∧ Cut K) := by
  obtain ⟨z,p,v,k,e,g,_,c,_,b,m,j,t⟩ :=
    projection_plan P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  rcases b.alternative P.realizes with l | ⟨l, r⟩
  · exact Or.inl ⟨z,p,v,k,e,by omega,by omega,fun _ => t (by omega)⟩
  · exact Or.inr ⟨by omega, r⟩

theorem crossing_bound (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients))
    (v : curvature P.coefficients < 96 ∨ ¬ Cut K) :
    HasProjection K (crossings K) ∧ 24*(crossings K : ℤ) ≤ 5*curvature P.coefficients := by
  refine ⟨(minimum P).1, ?_⟩
  rcases first_bound P h u with ⟨_,_,_,_,_,_,a,_⟩ | ⟨b, c⟩
  · exact a
  exact (v.elim (not_lt.mpr b) (fun d => d c)).elim

end Jones.Arborescent.Pillow.Geometry.Screen
