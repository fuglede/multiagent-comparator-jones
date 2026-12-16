import ArborescentTopology.Whole

/-!
# Crossing bounds in the ambient isotopy class of a determinant-one Conway presentation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Raw (Marks Expr Trace)
open Raw.Laurent Three Redraw Insertion
open Assembly Jones.Arborescent.Tree

variable {K : Set RoundThree}

/-- Any cost certified for this particular marked reduction can be
realized without cutting the knot into separate representatives. -/
theorem trace_projection (P : Diagram.Presentation K)
    {ρ : Marks} {z : Presentation} {p : Picture z} {s t : V} {c : ℤ}
    (h : Trace ρ P.left.raw P.right.raw p) (w : p.Words s t c) :
    ∃ Q : Diagram.Presentation K, (Q.left.count:ℤ)+Q.right.count = c ∧
      HasProjection K (Q.left.count+Q.right.count) ∧ (crossings K:ℤ) ≤ c := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  obtain ⟨Q,e⟩ := (single_diagram h w a b).presentation
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))
  have g := presented_projection Q
  have t := g.bound
  exact ⟨Q,e,g,by omega⟩

theorem reduction_bound (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) (s t : V) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      z.score.curvature = curvature P.coefficients ∧
      LMO.connected z = (z.score.level:Rat) ∧
      48*z.score.level ≤ curvature P.coefficients ∧
      curvature P.coefficients ≤ 288*z.score.level ∧
      (curvature P.coefficients = 48*z.score.level ↔ Connector.sharp z) ∧
      (z.score.level = 1 ↔ Connector.first z) ∧
      ∃ c, p.Words s t c ∧ (crossings K:ℤ) ≤ c ∧
        2*c ≤ 63*z.score.level ∧ 24*c ≤ 5*curvature P.coefficients ∧
        (24*(crossings K:ℤ) = 5*curvature P.coefficients → Connector.sharp z) ∧
        ∃ d, (Stability.reduce p).Words s t d ∧ 0 ≤ d ∧
          4*d ≤ 5*(curvature P.coefficients - 48*z.score.level) ∧
          4*d ≤ 5*curvature P.coefficients - 24*(crossings K:ℤ) := by
  have f := Diagram.oriented_represents _ _ (P.single h)
  change Represents P.left.raw P.right.raw _ P.coefficients at f
  obtain ⟨z,p,v,k,e,_,g,i,_,l,r,_,_,c,w,_,_,m,j,t',d,w',a,b,z'⟩ := Raw.main f u ρ s t
  obtain ⟨_,_,_,q⟩ := trace_projection P v w
  exact ⟨z,p,v,k,e,g,i,r,l,c,w,q,m,j,fun _ => t' (by omega),d,w',a,b,by omega⟩

theorem global_bound (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    HasProjection K (crossings K) ∧
      24*(crossings K:ℤ) ≤ 5*curvature P.coefficients ∧
      (¬Unknotted K → 48 ≤ curvature P.coefficients) ∧
      ∃ z, ∃ p : Picture z, Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
        z.score.curvature = curvature P.coefficients ∧
        LMO.connected z = (z.score.level:Rat) ∧
        48*z.score.level ≤ curvature P.coefficients ∧
        curvature P.coefficients ≤ 288*z.score.level ∧
        2*(crossings K:ℤ) ≤ 63*z.score.level ∧
        (24*(crossings K:ℤ) = 5*curvature P.coefficients → Connector.sharp z) := by
  obtain ⟨z,p,v,k,e,g,i,_,_,c,_,b,m,j,t,_⟩ :=
    reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  exact ⟨(minimum P).1,by omega,P.gap h u,z,p,v,k,e,g,i,by omega,t⟩

end Jones.Arborescent.Pillow.Geometry.Screen
