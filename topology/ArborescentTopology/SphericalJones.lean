import ArborescentTopology.CircuitChange

/-!
# The normalized bracket of a regular spherical projection of a knot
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

theorem unique (P : Projection K n) (p : Next (D.index u) π) (q : Next (E.index v) τ) :
    Sense.normalized u D π = Sense.normalized v E τ := by
  obtain ⟨e,h⟩ := Sense.names D E
  unfold Sense.normalized
  rcases h.order p q with l|l
  · exact Bracket.polynomial_rename l (h.sign P u v)
  exact (Bracket.polynomial_rename l (h.sign P u v)).trans (Bracket.polynomial_reverse τ _).symm

/-- Coefficients in t of the spherical projection. The overstrand, the
positive local axes, and the cyclic ordering determine all signs and states. -/
def polynomial (P : Projection K n) (c : IsCircle K) : ℤ → ℤ :=
  let D := Classical.choice P.list
  let u := Classical.choice c
  Sense.normalized u D (Bracket.ordered D u).choose

theorem compute (P : Projection K n) (c : IsCircle K) (p : Next (D.index u) π) :
    P.polynomial c = Sense.normalized u D π :=
  P.unique (Bracket.ordered _ _).choose_spec p

theorem span (P : Projection K n) (c : IsCircle K) {r l}
    (b : P.polynomial c r ≠ 0) (d : P.polynomial c l ≠ 0) : r-l ≤ (n:ℤ) := by
  obtain ⟨D⟩ := P.list
  obtain ⟨u⟩ := c
  obtain ⟨π,p⟩ := Bracket.ordered D u
  rw [P.compute ⟨u⟩ p] at b d
  exact Sense.span p b d

theorem empty (P : Projection K 0) (c : IsCircle K) (k) :
    P.polynomial c k = if k = 0 then 1 else 0 := Bracket.empty_coefficient _ _ k

theorem displayed (P : Projection K n) (c : IsCircle K) {a : Poly} :
    Bracket.Displays K n a ↔ P.polynomial c = coeff a := by
  constructor
  · intro j
    obtain ⟨D⟩ := P.list
    obtain ⟨u⟩ := c
    obtain ⟨π,p⟩ := Bracket.ordered D u
    rw [P.compute ⟨u⟩ p]
    exact funext (j D u π p)
  intro j D u π p
  rw [← P.compute c p,j]
  exact fun _ => rfl

theorem conway (A : Presentation K) (h : IsConnected K) :
    ∃ L, Ambient K L ∧ ∃ (c : IsCircle L) (P : Projection L (A.left.count+A.right.count)),
      P.polynomial c = coeff A.coefficients := by
  obtain ⟨L,u,c,P,e⟩ := Bracket.display A h
  exact ⟨L,u,c,P,(P.displayed c).mp e⟩

theorem family {p : ℕ} (a : 0 < n) (b : p ≤ n) :
    ∃ L, Ambient (Series.knot n p) L ∧ ∃ (c : IsCircle L) (P : Projection L (11*(n+1))),
      P.polynomial c = coeff (Series.poly n p) := by
  obtain ⟨L,u,c,P,e⟩ := Bracket.family_display a b
  exact ⟨L,u,c,P,(P.displayed c).mp e⟩

theorem family_bound (a : 0 < n) (P : Projection K m) (c : IsCircle K)
    (e : P.polynomial c = coeff (Series.poly n n)) : 7*n+6 ≤ m := by
  obtain ⟨l,r,v,t,w,_⟩ := Series.span n a
  have := P.span c (l := l) (r := r) (by rwa [e]) (by rwa [e])
  omega

end Projection

end Jones.Arborescent.Pillow.Geometry.Screen
