import ArborescentTopology.IntegralResponse

/-!
# The splice defect from the derivatives of four explicit knot diagrams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods Three
attribute [local instance] Branched.two_pos

/-- A new presentation of the same exterior in which the horizontal
column is the preferred longitude. -/
structure Normalization (d : Diagram) where
  diagram : Diagram
  piece : Exterior (Piece.diagram d).X diagram
  chart : Splice.Chart d.raw.col diagram.raw.col
  normal : diagram.raw.vec = eta

variable {d e : Diagram} {a b : Expr}

theorem normalization (h : Primitive d.raw.vec) : Nonempty (Normalization d) := by
  obtain ⟨z,⟨E⟩,j,p⟩ := normalize d h
  exact ⟨⟨z,E,j,p⟩⟩

namespace Normalization

theorem difference (N : Normalization d) : response N.diagram = f d.raw.col + 1 :=
  response_index N.chart N.normal

theorem independent (N M : Normalization d) : response N.diagram = response M.diagram :=
  N.difference.trans M.difference.symm

theorem nonnegative (N : Normalization d) :
    ∃ n : ℤ, 0 ≤ n ∧ response N.diagram = 24 * (n:Rat) := by
  obtain ⟨n,k,t⟩ := integral_index N.diagram.raw (by rw [N.normal];exact ⟨1,0,rfl⟩)
  exact ⟨n,k,by rw [response,derivative_difference N.normal];exact t⟩

end Normalization

def defect (d e : Diagram) (a b : Expr) :=
  curvature (d.polynomial e) - curvature (d.polynomial (draw b)) -
    curvature (e.polynomial (draw a))

theorem defect_formula (h : Det d.raw.col e.raw.col) (u : Substitute d a) (v : Substitute e b)
    (M : Normalization d) (N : Normalization e) :
    2 * (defect d e a b : Rat) = response M.diagram * response N.diagram := by
  have t := Raw.cut u.matches v.matches (Expr.rational u.rational)
    (Expr.rational v.rational) h
  rw [K_symm a.col e.raw.col,(oriented_represents d e (single_unit h)).invariants.2,
    (v.knot h).2.2,(u.knot h.symm).2.2] at t
  rw [M.difference,N.difference,defect]
  push_cast
  exact t

theorem defect_multiple (h : Det d.raw.col e.raw.col) (u : Substitute d a) (v : Substitute e b)
    (M : Normalization d) (N : Normalization e) :
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ response M.diagram = 24 * (m:Rat) ∧
      response N.diagram = 24 * (n:Rat) ∧ defect d e a b = 288*m*n := by
  obtain ⟨m,k,l⟩ := M.nonnegative
  obtain ⟨n,j,r⟩ := N.nonnegative
  have t := defect_formula h u v M N
  rw [l,r] at t
  refine ⟨m,n,k,j,l,r,?_⟩
  apply Rat.intCast_inj.mp
  push_cast
  linarith

theorem diagram_splice {K : Set RoundThree} (P : Presentation K)
    (k : IsConnected K) (j : V.UnitVal (value P.coefficients)) :
    Spliced (Branched.closure P) (Piece.diagram P.left).cover (Piece.diagram P.right).cover ∧
    ∃ (a b : Expr) (M : Normalization P.left) (N : Normalization P.right),
      Substitute P.left a ∧ Substitute P.right b ∧
      IsCircle (P.left.close (draw b)) ∧ IsCircle (P.right.close (draw a)) ∧
      V.UnitVal (value (P.left.polynomial (draw b))) ∧
      V.UnitVal (value (P.right.polynomial (draw a))) ∧
      ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ response M.diagram = 24 * (m:Rat) ∧
        response N.diagram = 24 * (n:Rat) ∧
        curvature P.coefficients - curvature (P.left.polynomial (draw b)) -
          curvature (P.right.polynomial (draw a)) = 288*m*n := by
  have h := (oriented_represents _ _ (P.single k)).det j
  obtain ⟨a,b,u,v⟩ := substitutes h
  obtain ⟨l,r⟩ := unit_columns P k j
  obtain ⟨M⟩ := normalization l
  obtain ⟨N⟩ := normalization r
  exact ⟨cover_splice P k j,a,b,M,N,u,v,(v.knot h).1,(u.knot h.symm).1,
    (v.knot h).2.1,(u.knot h.symm).2.1,defect_multiple h u v M N⟩

end Jones.Arborescent.Pillow.Geometry.EvenFillings
