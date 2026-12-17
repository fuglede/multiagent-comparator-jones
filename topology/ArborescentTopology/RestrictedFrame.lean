import ArborescentTopology.RestrictedTriple

/-!
# Recognition of the spherical triple in the presence of free products
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Assembly Jones.Arborescent.Tree

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}
    {x y z : Expr} {A B C : Set Ball}

theorem restricted_filling {U : Piece A} {V : Piece B} (d : BranchMap r τ K)
    (j : Standard τ) (h : RestrictedLoops W) (m : Ambient K (Three.round '' numerator A B))
    (p : Axial U.cover) (q : Axial V.cover) : RestrictedLoops (filling U.cover V.cover).Space := by
  obtain ⟨_,u,_⟩ := presented_cover U.cover V.cover m
  obtain ⟨e,_⟩ := Comparison.unique u d (p.close q) j
  exact h.move e

theorem axial_cap {v : V} (p : Periods.Primitive v) :
    ∃ B : Cap v, Axial B.cover := by
  obtain ⟨a,b,t⟩ := p
  let g : M.Marking := ⟨⟨v.q,-b,v.p,a⟩,⟨0,0⟩⟩
  have e : g.linearPart.act ⟨1,0⟩ = v := by apply V.eq <;> simp [g,M.act]
  rw [← e]
  obtain ⟨B,h,_⟩ := marked_cap g (by simp only [g,M.det];grind)
  exact ⟨B,h⟩

theorem restricted_frame {v : Vertex} {f : Frame v} (d : BranchMap r τ K)
    (j : Standard τ) (h : RestrictedLoops W) (a : Placed join x A) (b : Placed join y B)
    (c : Placed join z C) (u : x.box) (r : y.box) (w : z.box)
    (e : f.a.x = orient z.vec) (g : f.b.x = orient x.vec) (o : f.c.x = orient y.vec)
    (l : 2 ≤ v.a) (m : 2 ≤ v.b) (n : 2 ≤ v.c)
    (t : Ambient K (Three.round '' numerator (join A B) C)) : Connector.Poincare v := by
  apply Triangle.spherical f l m n
  have i : v.a.natAbs = z.vec.q.natAbs := by rw [f.denoms.1,e,integral_sign]; omega
  have k : v.b.natAbs = x.vec.q.natAbs := by rw [f.denoms.2.1,g,integral_sign]; omega
  have J : v.c.natAbs = y.vec.q.natAbs := by rw [f.denoms.2.2,o,integral_sign]; omega
  rw [i,k,J]
  obtain ⟨U,p⟩ := prepare a
  obtain ⟨V,q⟩ := prepare b
  obtain ⟨F,s⟩ := prepare c
  obtain ⟨L,α⟩ := axial_cap (p.rational u).primitive
  obtain ⟨M,β⟩ := axial_cap (q.rational r).primitive
  obtain ⟨N,γ⟩ := axial_cap (s.rational w).primitive
  rw [a.rational_eq u,b.rational_eq r,c.rational_eq w] at t
  let R : Piece (Ball.slope x.vec) := ⟨Solid,L.cover⟩
  let S : Piece (Ball.slope y.vec) := ⟨Solid,M.cover⟩
  let T : Piece (Ball.slope z.vec) := ⟨Solid,N.cover⟩
  have t' := restricted_filling (U := R.sum S) (V := T) d j h t (α.sum β) γ
  exact restricted_triple L.profile M.profile N.profile (by omega) (by omega) (by omega) t'

end Jones.Arborescent.Pillow.Geometry.Direct
