import ArborescentTopology.NetworkReadings

/-!
# Invariance and crossing bounds along finite sequences of diagram moves
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder Diagram Raw.Laurent
open scoped Classical

namespace Projection

variable {K L : Set RoundThree} {n m : ℕ} {u v : Angle ≃ₜ K} {D E : Crossings K n}
    {π τ : Equiv.Perm (Visit n)}

open Bracket.Model

def diagram (P : Projection K n) (c : IsCircle K) :=
  let D := Classical.choice P.list
  let u := Classical.choice c
  ofVisits (Bracket.ordered D u).choose (Sense.signAt u D)

theorem read (P : Projection K n) (c : IsCircle K) (p : Next (D.index u) π) :
    Move (P.diagram c) (ofVisits π (Sense.signAt u D)) :=
  Move.same_projection P (Bracket.ordered _ _).choose_spec p

theorem reidemeister {P : Projection K n} {Q : Projection L m} {a : IsCircle K} {b : IsCircle L}
    (h : Move (P.diagram a) (Q.diagram b)) : P.polynomial a = Q.polynomial b := by
  obtain ⟨D⟩ := P.list
  obtain ⟨E⟩ := Q.list
  obtain ⟨u⟩ := a
  obtain ⟨v⟩ := b
  obtain ⟨π,p⟩ := Bracket.ordered D u
  obtain ⟨τ,q⟩ := Bracket.ordered E v
  exact ((P.read ⟨u⟩ p).symm.trans (h.trans (Q.read ⟨v⟩ q))).equal.projection P Q p q

theorem span_after_moves {P : Projection K n} {a : IsCircle K} {f : Poly}
    (e : P.polynomial a = coeff f) {w : ℤ} (k : Raw.FamilyPoly.Span f w)
    {τ : Equiv.Perm (Visit m)} {d : Fin m → Bool} (j : Bracket.Cyclic τ)
    (h : Move (P.diagram a) (ofVisits τ d)) : w ≤ (m:ℤ) := by
  obtain ⟨D⟩ := P.list
  obtain ⟨u⟩ := a
  obtain ⟨π,p⟩ := Bracket.ordered D u
  obtain ⟨l,r,rfl,b,t,_⟩ := k
  rw [P.compute ⟨u⟩ p] at e
  exact ((P.read ⟨u⟩ p).symm.trans h).width j (l := l) (r := r)
    (by change Sense.normalized _ _ _ _ ≠ 0; rwa [e])
    (by change Sense.normalized _ _ _ _ ≠ 0; rwa [e])

theorem family_moves (h : 0 < n) :
    ∃ K, Ambient (Series.knot n n) K ∧ ∃ (a : IsCircle K) (P : Projection K (11*(n+1))),
      P.polynomial a = coeff (Series.poly n n) ∧
      ∀ {m : ℕ} (τ : Equiv.Perm (Visit m)) (d : Fin m → Bool),
        Bracket.Cyclic τ → Move (P.diagram a) (ofVisits τ d) → 7*n+6 ≤ m := by
  obtain ⟨K,t,a,P,e⟩ := family h le_rfl
  refine ⟨K,t,a,P,e,fun τ d j w => ?_⟩
  have := span_after_moves e (Series.span _ h) j w
  omega

/-- Geometric comparison still required for passing between arbitrary
projections of ambiently isotopic embedded circles. -/
def ReidemeisterProperty : Prop :=
  ∀ {K L : Set RoundThree} {n m : ℕ} (P : Projection K n) (Q : Projection L m)
    (a : IsCircle K) (b : IsCircle L), Ambient K L → Move (P.diagram a) (Q.diagram b)

theorem ReidemeisterProperty.compare (h : ReidemeisterProperty)
    (A : Presentation K) (c : IsConnected K) (Q : Projection L m) (t : Ambient K L) :
    ∃ a : IsCircle L, Q.polynomial a = coeff A.coefficients := by
  obtain ⟨M,j,b,P,e⟩ := conway A c
  have u := j.symm.trans t
  have a : IsCircle L := by
    obtain ⟨H,_,l⟩ := u
    rw [← l]
    exact b.image _
  exact ⟨a,(reidemeister (h P Q b a u)).symm.trans e⟩

theorem ReidemeisterProperty.lower (h : ReidemeisterProperty)
    (A : Presentation K) (c : IsConnected K) {w : ℤ} (k : Raw.FamilyPoly.Span A.coefficients w) :
    w ≤ (crossings K:ℤ) := by
  obtain ⟨L,j,Q⟩ := (minimum A).1
  obtain ⟨a,e⟩ := h.compare A c Q j
  obtain ⟨l,r,rfl,b,t,_⟩ := k
  exact Q.span a (l := l) (r := r) (by rwa [e]) (by rwa [e])

end Projection

end Jones.Arborescent.Pillow.Geometry.Screen
