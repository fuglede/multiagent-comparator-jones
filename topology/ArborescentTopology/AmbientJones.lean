import ArborescentTopology.TrailRegular

/-!
# The Jones coefficients of an embedded circle are independent of its projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Diagram Raw Raw.Laurent
open scoped Classical

variable {K L : Set RoundThree} {n m : ℕ} {f g : ℤ → ℤ}

theorem Projection.invariant (P : Projection K n) (Q : Projection L m)
    (a : IsCircle K) (b : IsCircle L) (t : Ambient K L) :
    P.polynomial a = Q.polynomial b :=
  Trail.regularization.polynomial a b t

/-- A witness is a projection of any ambient representative. -/
def HasJones (K : Set RoundThree) (f : ℤ → ℤ) :=
  ∃ L, Ambient K L ∧ ∃ (m : ℕ) (Q : Projection L m) (b : IsCircle L), Q.polynomial b = f

theorem Projection.represents (P : Projection K n) (a : IsCircle K) :
    HasJones K (P.polynomial a) :=
  ⟨K,ambient_refl _,n,P,a,rfl⟩

theorem HasJones.motion (h : HasJones K f) (t : Ambient K L) : HasJones L f := by
  obtain ⟨M,j,p⟩ := h
  exact ⟨M,t.symm.trans j,p⟩

theorem HasJones.unique (p : HasJones K f) (q : HasJones K g) : f = g := by
  obtain ⟨M,t,_,P,a,rfl⟩ := p
  obtain ⟨N,u,_,Q,b,rfl⟩ := q
  exact P.invariant Q a b (t.symm.trans u)

theorem HasJones.coefficients (h : HasJones K f) (Q : Projection L m)
    (b : IsCircle L) (t : Ambient K L) : Q.polynomial b = f :=
  (Q.represents b).unique (h.motion t)

theorem HasProjection.jones (h : HasProjection K n) (a : IsCircle K) :
    ∃! f, HasJones K f := by
  obtain ⟨L,u,Q⟩ := h
  have t := (Q.represents (a.motion u)).motion u.symm
  exact ⟨_,t,fun _ e => e.unique t⟩

theorem HasJones.span (h : HasJones K f) {r l : ℤ} (p : f r ≠ 0) (q : f l ≠ 0) :
    r - l ≤ (crossings K:ℤ) := by
  obtain ⟨M,u,m,P,a,e⟩ := h
  obtain ⟨L,t,Q⟩ := (show HasProjection K m from ⟨M,u,P⟩).minimum
  have b := a.motion (u.symm.trans t)
  have k := (Q.invariant P b a (t.symm.trans u)).trans e
  exact Q.span b (l:=l) (r:=r) (by rwa [k]) (by rwa [k])

end Jones.Arborescent.Pillow.Geometry.Screen
