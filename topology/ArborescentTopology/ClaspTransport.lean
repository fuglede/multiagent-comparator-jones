import ArborescentTopology.SwitchTransport

/-!
# A diagram criterion for comparing projections at every finite order
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

variable {u v w : ℝ → ℝ} {k r : ℕ}

variable {F G H : List Bool → ℝ → ℝ}

/-- Both components admit diagram reductions to the same knot, on
both sides of the distinguished crossing. -/
structure Cables (A : Network) where
  clasp : Clasp
  plus : PairData
  minus : PairData
  positive : Move plus.both clasp.plus
  negative : Move minus.both clasp.minus
  first : ∀ i, Move (plus.part i) A
  second : ∀ i, Move (minus.part i) A

variable {A B : Network} {D E : PairData}

theorem PairData.square (t : ∀ i, Move (D.part i) A) (v : x ≠ 0) : D.denom x = Squared A x := by
  rw [PairData.denom,(t _).value v,(t _).value v,Squared,pow_two]

theorem Connects.squared {C U : Network} (h : Connects n D E)
    (j : Move D.both C) (k : Move E.both U) (t : ∀ i, Move (D.part i) A)
    (r : ∀ i, Move (E.part i) B) : Ratio n C.value U.value (Squared A) (Squared B) := by
  refine Order.congr h.ratio ?_
  intro x v
  dsimp only
  rw [← j.value v,← k.value v,← PairData.square t v,← PairData.square r v]

def Linked (n : ℕ) (A B : Network) :=
  ∃ (C : Cables A) (D : Cables B), Connects n C.plus D.plus ∧ Connects n C.minus D.minus

theorem Linked.compares (h : Linked n A B) : Compares n A B := by
  obtain ⟨C,D,j,k⟩ := h
  exact ⟨C.clasp,D.clasp,j.squared C.positive D.positive C.first D.first,
    k.squared C.negative D.negative C.second D.second⟩

open Diagram

theorem linked_polynomial {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ j : ℕ, Linked (j+1) (P.diagram a) (Q.diagram b)) :
    P.polynomial a = Q.polynomial b :=
  compare_all fun j => (p j).compares

theorem linked_width {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ j : ℕ, Linked (j+1) (P.diagram a) (Q.diagram b))
    {r l} (t : P.polynomial a r ≠ 0) (v : P.polynomial a l ≠ 0) : r - l ≤ (m:ℤ) := by
  rw [linked_polynomial p] at t v
  exact Q.span b t v

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
