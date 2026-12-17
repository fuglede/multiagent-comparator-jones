import ArborescentTopology.SquaredTests

/-!
# Recovering a knot from two oriented parallel links related by a crossing change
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

variable {A B C : Network}

/-- Agreement of two link values divided by the product of their single
component values, written by cross multiplication. -/
def Ratio (n : ℕ) (u v a b : ℝ → ℝ) :=
  Agree n (fun x => u x*b x) (fun x => v x*a x)

theorem Ratio.refl (n : ℕ) (u a) : Ratio n u u a a := Agree.refl _ _

theorem Ratio.symm {u v} (h : Ratio n u v f g) : Ratio n v u g f := Agree.symm h

theorem Ratio.trans {u v w a b c : ℝ → ℝ} (h : Ratio n u v a b) (p : Ratio n v w b c)
    (hu : Laurent u) (hw : Laurent w) (ha : Laurent a) (hb : Laurent b) (hc : Laurent c)
    (k : b 1 ≠ 0) : Ratio n u w a c := by
  apply Order.cancel ((hu.mul hc).sub (hw.mul ha)) hb k
  exact ((Order.factor h hc).add (Order.factor p ha)).congr (by intro _ _;ring)

/-- The oriented smoothing gives one circle by a diagram derivation. -/
structure Clasp where
  names : Type
  [finite : Fintype names]
  site : Site names
  rest : List (Gate names)
  opens : Move (network names (site.along rest)) (network Unit [])

attribute [instance] Clasp.finite

def Clasp.plus (C : Clasp) := network _ (C.site.over :: C.rest)
def Clasp.minus (C : Clasp) := network _ (C.site.under :: C.rest)

theorem Clasp.skein_eq (C : Clasp) (t : x ≠ 0) :
    x⁻¹^2*C.plus.value x - x^2*C.minus.value x = (x⁻¹-x)*delta x := by
  have p := skein C.site C.rest t
  unfold value at p
  rw [C.opens.value t,Network.circle x t] at p
  exact p

def Squared (A : Network) (x : ℝ) := A.value x^2

theorem squared (A : Network) : Laurent (Squared A) := A.laurent.pow 2

def Compares (n : ℕ) (A B : Network) :=
  ∃ C D : Clasp,
    Ratio n C.plus.value D.plus.value (Squared A) (Squared B) ∧
    Ratio n C.minus.value D.minus.value (Squared A) (Squared B)

theorem Compares.drop (h : Compares (n+1) A B) : Agree n (Squared A) (Squared B) := by
  obtain ⟨C,D,p,q⟩ := h
  have t := (Order.factor p (Laurent.inv.pow 2)).sub (Order.factor q (Laurent.id.pow 2))
  apply Agree.symm
  apply Order.cancel ((squared B).sub (squared A)) Laurent.delta (by norm_num [delta])
  apply Order.strip_step (((squared B).sub (squared A)).mul Laurent.delta)
  refine t.congr ?_
  intro x v
  have r := C.skein_eq v
  have s := D.skein_eq v
  linear_combination -(Squared B x)*r + (Squared A x)*s

theorem compares_all (p : ∀ n : ℕ, Compares (n+1) A B) (t : x ≠ 0) :
    A.value x ^ 2 = B.value x ^ 2 :=
  Agree.separate (fun n => (p n).drop) t

theorem Compares.agree (p : Compares (n+1) A B) (q : A.value 1+B.value 1 ≠ 0) :
    Agree n A.value B.value := Order.squares A.laurent B.laurent q p.drop

open Diagram

theorem compare_projection {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ j : ℕ, Compares (j+1) (P.diagram a) (Q.diagram b))
    (q : (P.diagram a).value 1 + (Q.diagram b).value 1 ≠ 0) :
    P.polynomial a = Q.polynomial b :=
  Agree.projection (fun j => (p j).agree q)

theorem compare_span {K L : Set RoundThree} {P : Projection K n} {Q : Projection L m}
    {a : IsCircle K} {b : IsCircle L}
    (p : ∀ j : ℕ, Compares (j+1) (P.diagram a) (Q.diagram b))
    {r l} (t : P.polynomial a r ≠ 0) (v : P.polynomial a l ≠ 0) : r - l ≤ (m:ℤ) :=
  squared_span (Q := Q) (b := b) (fun _ k => compares_all p k) t v

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
