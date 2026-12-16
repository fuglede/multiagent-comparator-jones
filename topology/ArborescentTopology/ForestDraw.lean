import ArborescentTopology.IntegralLeaf

/-!
# Transporting the complete reduction trace to closed diagrams in the three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Redraw

open Topology unitInterval Ball SumBall

open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree Three

/-- At each vertical cut we retain the actual two subballs, with the
original isotopy and the two capped closures. Costs add across these cuts. -/
def Pieces : Presentation → Set Model → ℤ → Prop
  | .sum p q, S, n =>
    ∃ (A B : Set Ball) (i j : ℤ), Collared A ∧ Collared B ∧
      Ambient S (numerator (join A B) (slope ⟨0,1⟩)) ∧
      Pieces p (numerator A (slope ⟨0,1⟩)) i ∧
      Pieces q (numerator B (slope ⟨0,1⟩)) j ∧ n = i+j
  | _, S, n => ClosedDraw S n

variable {x y : Expr} {A B : Set Ball} {n : ℤ} {s t : V} {ρ : Marks}
variable {d : Presentation} {p : Picture d}

theorem Pieces.pre {S T} (h : Pieces d T n) (r : Ambient S T) : Pieces d S n := by
  cases d with
  | empty | single | split => exact ClosedDraw.pre h r
  | sum =>
    obtain ⟨A,B,i,j,a,b,k,l,u,v⟩ := h
    exact ⟨A,B,i,j,a,b,r.trans k,l,u,v⟩

theorem realize_trace (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (w : p.Words s t n) : Pieces d (numerator A B) n := by
  induction h generalizing A B n with
  | root r _ i =>
    obtain ⟨D,E,u,v,m⟩ := root_motion r a b
    exact (i u v w).pre m
  | wind u v f _ i =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,m⟩ := wind_motion x y z u v f
    exact (i g y w).pre (k.trans m)
  | split u v _ _ i j =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    obtain ⟨l,r,c,e,m⟩ := w
    exact ⟨D,E,l,r,placed_collared x,placed_collared y,k,i x infinity c,j y infinity e,m⟩
  | base u v r =>
    have t : n = 0 := w
    rw [t]
    exact base a b u v r
  | triple u v r e g f =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨_,_,_,l,m,c,rfl⟩ := w
    exact (triple x y z u v r e g f l m c).pre k
  | edge u v m _ =>
    obtain ⟨_,_,_,l,r,c,rfl⟩ := w
    exact edge a b u v m l r c

theorem ClosedDraw.presentation {K : Set RoundThree} {S : Set Model} (a : ClosedDraw S n)
    (h : Ambient K (Three.round '' S)) :
    ∃ P : Diagram.Presentation K, (P.left.count:ℤ) + P.right.count = n := by
  obtain ⟨d,e,m,r⟩ := a
  exact ⟨⟨d,e,h.trans (m.transport Three.round)⟩,r⟩

theorem realized_bound {w : ℤ} {v : Raw.Laurent.Poly} (a : Placed join x A) (b : Placed join y B)
    (r : Raw.Laurent.Represents x y w v) (u : V.UnitVal (Raw.Laurent.value v)) (ρ : Marks)
    (s t : V) :
    ∃ z, ∃ p : Picture z, Trace ρ x y p ∧ z.score.curvature = Raw.Laurent.curvature v ∧
      LMO.connected z = (z.score.level:Rat) ∧
      48*z.score.level ≤ Raw.Laurent.curvature v ∧ Raw.Laurent.curvature v ≤ 288*z.score.level ∧
      ∃ c, p.Words s t c ∧ Pieces z (numerator A B) c ∧
        2*c ≤ 63*z.score.level ∧ 24*c ≤ 5*Raw.Laurent.curvature v ∧
        (24*c = 5*Raw.Laurent.curvature v → Connector.sharp z) := by
  obtain ⟨z,p,h,k,e,_,l,r,_,_,_,_,_,c,q,_,_,m,j,g,_⟩ := Raw.main r u ρ s t
  exact ⟨z,p,h,k,e,l,r,c,q,realize_trace h a b q,m,j,g⟩

theorem diagram_bound {K : Set RoundThree} (P : Diagram.Presentation K) (h : IsConnected K)
    (u : V.UnitVal (Raw.Laurent.value P.coefficients)) (ρ : Marks) (s t : V) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      z.score.curvature = Raw.Laurent.curvature P.coefficients ∧
      LMO.connected z = (z.score.level:Rat) ∧
      48*z.score.level ≤ Raw.Laurent.curvature P.coefficients ∧
      Raw.Laurent.curvature P.coefficients ≤ 288*z.score.level ∧
      ∃ c, p.Words s t c ∧ Pieces z (numerator P.left.realize P.right.realize) c ∧
        2*c ≤ 63*z.score.level ∧ 24*c ≤ 5*Raw.Laurent.curvature P.coefficients ∧
        (24*c = 5*Raw.Laurent.curvature P.coefficients → Connector.sharp z) := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  have f := Diagram.oriented_represents _ _ (P.single h)
  obtain ⟨z,p,v,k,e,g,i,c,w,q,m,j,t'⟩ := realized_bound a b f u ρ s t
  exact ⟨z,p,v,k,e,g,i,c,w,q.pre (numerator_relative l r).symm,m,j,t'⟩

end Jones.Arborescent.Pillow.Geometry.Redraw
