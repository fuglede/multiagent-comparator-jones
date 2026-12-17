import ArborescentTopology.TriangleDenominators

/-!
# Restrictions on reduced Conway presentations with finite cover group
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

theorem finite_filling {U : Piece A} {V : Piece B} (d : BranchMap r τ K)
    (j : Standard τ) (h : FiniteLoops W) (m : Ambient K (Three.round '' numerator A B))
    (p : Axial U.cover) (q : Axial V.cover) : FiniteLoops (filling U.cover V.cover).Space := by
  obtain ⟨_,u,_⟩ := presented_cover U.cover V.cover m
  obtain ⟨e,_⟩ := Comparison.unique u d (p.close q) j
  intro x
  have := h (e x)
  exact Finite.of_injective _ (homeo e x)

theorem one_simple_side (d : BranchMap r τ K) (j : Standard τ) (h : FiniteLoops W)
    (a : Placed join x A) (b : Placed join y B) (m : Ambient K (closeCap (join A B))) :
    HasSimpleCover (closeCap A) ∨ HasSimpleCover (closeCap B) := by
  obtain ⟨U,p⟩ := prepare a
  obtain ⟨V,q⟩ := prepare b
  obtain ⟨F,k,e⟩ := marked_cap verticalMark (by decide)
  let L : Piece (Ball.slope ⟨0,1⟩) := ⟨Solid,F.cover⟩
  have t := finite_filling (U := U.sum V) (V := L) d j h m (p.axial.sum q.axial) k
  rcases finite_split (C := U.cover) (F := V.cover) p.localExt q.localExt
      solid_extension F.profile t with l|u
  · exact .inl ⟨_,_,inferInstance,inferInstance,_,_,round_cover U.cover F.cover,p.axial.close k,
      simple_of_generated (B := F) p.localExt e l⟩
  exact .inr ⟨_,_,inferInstance,inferInstance,_,_,round_cover V.cover F.cover,q.axial.close k,
    simple_of_generated (B := F) q.localExt e u⟩

theorem finite_frame {v : Vertex} {f : Frame v} (d : BranchMap r τ K)
    (j : Standard τ) (h : FiniteLoops W) (a : Placed join x A) (b : Placed join y B)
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
  have t' := finite_filling (U := U.sum V) (V := F) d j h t (p.axial.sum q.axial) s.axial
  exact finite_triple p.localExt q.localExt s.localExt (p.rational u)
    (q.rational r) (s.rational w) (by omega) (by omega) (by omega) t'

end Jones.Arborescent.Pillow.Geometry.Direct
