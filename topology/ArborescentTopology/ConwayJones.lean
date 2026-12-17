import ArborescentTopology.AmbientJones

/-!
# Intrinsic Jones coefficients of Conway knots and the full span bound for the family
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Diagram Raw Raw.Laurent
open scoped Classical

variable {K L : Set RoundThree} {n m : ℕ} {f g : ℤ → ℤ}

theorem conway_jones (P : Presentation K) (h : IsConnected K) :
    HasJones K (coeff P.coefficients) := by
  obtain ⟨L,u,c,Q,e⟩ := Projection.conway P h
  exact ⟨L,u,_,Q,c,e⟩

theorem coefficient_invariant (P : Presentation K) (Q : Presentation L)
    (h : IsConnected K) (t : Ambient K L) :
    coeff P.coefficients = coeff Q.coefficients :=
  ((conway_jones P h).motion t).unique
    (conway_jones Q (((P.isKnot h).motion t).connected))

theorem span_bound (P : Presentation K) (h : IsConnected K)
    {w : ℤ} (k : FamilyPoly.Span P.coefficients w) : w ≤ (crossings K:ℤ) :=
  Trail.regularization.lower P h k

theorem family_jones {p : ℕ} (a : 0 < n) (b : p ≤ n) :
    HasJones (Series.knot n p) (coeff (Series.poly n p)) := by
  obtain ⟨L,u,c,P,e⟩ := Projection.family a b
  exact ⟨L,u,_,P,c,e⟩

theorem family_distinct {p q : ℕ} (a : 0 < n) (b : p ≤ n) (c : q ≤ n)
    (t : Ambient (Series.knot n p) (Series.knot n q)) : p = q :=
  Series.different b c (congrFun (((family_jones a b).motion t).unique (family_jones a c)))

theorem family_lower (a : 0 < n) (P : Projection L m)
    (t : Ambient (Series.knot n n) L) : 7*n+6 ≤ m := by
  have b : IsCircle L := (((Series.family n a).1 ⟨n,by omega⟩).1).motion t
  exact Projection.family_bound a P b ((family_jones a le_rfl).coefficients P b t)

theorem family_crossings (a : 0 < n) :
    7*n+6 ≤ crossings (Series.knot n n) ∧ crossings (Series.knot n n) ≤ 11*(n+1) := by
  obtain ⟨L,u,_,P,_⟩ := Projection.family a le_rfl
  have t : HasProjection (Series.knot n n) (11*(n+1)) := ⟨L,u,P⟩
  obtain ⟨M,j,Q⟩ := t.minimum
  exact ⟨family_lower a Q j,t.bound⟩

end Jones.Arborescent.Pillow.Geometry.Screen
