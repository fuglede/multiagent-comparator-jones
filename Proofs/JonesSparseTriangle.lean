import Init.Grind

/-!
# The one-triangle obstruction

The two ways to satisfy the small derivative budget, a row identity,
and the fourth- and fifth-order inequalities in notes/jones-sparse-triangle.md.
The color expansion and its enumeration of terms are on paper.
-/

namespace Jones.SparseTriangle
open Lean.Grind

def cost (x : Int) := x*(x-1)

theorem lowCost (x : Int) : 0 ≤ cost x ∧
    (cost x ≤ 2 → ((x = 0 ∨ x = 1) ∧ cost x = 0) ∨
                  ((x = -1 ∨ x = 2) ∧ cost x = 2)) := by
  unfold cost
  by_cases small : x < -1
  · have := Int.mul_nonneg (show 0 ≤ -2-x by omega) (show 0 ≤ 1-x by omega)
    grind
  by_cases big : 2 < x
  · have := Int.mul_nonneg (show 0 ≤ x-3 by omega) (show 0 ≤ x-1 by omega)
    grind
  have : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with e | e | e | e <;> subst x <;> decide

theorem nonnegative (xs : List Int) : 0 ≤ (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := (lowCost x).1
    rw [List.map_cons, List.sum_cons]
    omega

/-- Count the zeros, the twos, and the negative ones in equation (1). -/
def hits (x : Int) (xs : List Int) : Int := (xs.count x : Int)

theorem budget (xs : List Int) (small : (xs.map cost).sum ≤ 2) :
    (xs.map cost).sum = 2*(hits 2 xs+hits (-1) xs) ∧
    xs.sum = (xs.length : Int)-hits 0 xs+hits 2 xs-2*hits (-1) xs := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    have bound := lowCost x
    have := nonnegative xs
    rw [List.map_cons, List.sum_cons] at small ⊢
    have tail := ih (by omega)
    unfold hits at tail ⊢
    rcases bound.2 (by omega) with ⟨e | e, c⟩ | ⟨e | e, c⟩ <;>
      subst x <;> simp <;> omega

theorem casesOfTriangle (xs : List Int) (m N : Int)
    (s : xs.sum = m) (eq : (xs.map cost).sum + N = 2)
    (missing : 0 ≤ N) (edges : (xs.length : Int)-1 ≤ m)
    (connected : N = 0 → (xs.length : Int) ≤ m) :
    hits (-1) xs = 0 ∧ hits 0 xs ≤ 1 ∧
    ((N = 0 ∧ hits 2 xs = 1) ∨ (N = 2 ∧ hits 2 xs = 0)) := by
  have h := budget xs (by omega)
  unfold hits at *
  omega

/-- Factor the numerator of the change in the nonzero row sum.
A=X^(-a), Y=X^(-1). -/
theorem rowDifference {R : Type} [CommRing R] (X Y A q : R)
    (loop : q = 2-X-Y) :
    A^2-Y^2+(q-2)*(A-Y) = (A-Y)*(A-X) := by
  grind

/-- All flags and indicators are counts. A zero fourth term
excludes both types of short paths and sets the remaining budget. -/
theorem fourth (R Q cycles paths p o contact : Int) (lower : Q+3 ≤ R)
    (q : 0 ≤ Q) (c : 0 ≤ cycles) (j : 0 ≤ paths) (i : 0 ≤ p)
    (k : 0 ≤ o) (o1 : o ≤ 1) (a : 0 ≤ contact)
    (onTri : 0 < p → 0 < o → 0 < contact)
    (few : 0 < o → cycles+paths = 0)
    (zero : R-9+18*(cycles+paths)+12*(p-o+contact) = 0) :
    cycles = 0 ∧ paths = 0 ∧ p = 0 ∧ contact ≤ o ∧
    (R = 9 ∨ R = 21) ∧ Q ≤ 18 ∧ (o = 0 → Q ≤ 6) := by
  omega

theorem fifth (base lengths extra paths vertex : Int)
    (b : base ≤ -102) (l : lengths ≤ 18) (e : extra ≤ 24)
    (v : vertex ≤ 0) (p : paths ≤ 60)
    (short : paths ≤ 24 ∨ vertex ≤ -72 ∨ lengths ≤ 6) :
    base+lengths+extra+paths+vertex < 0 := by
  omega

/-- Cut edges and changes of sign inside the marked subset of an
outside component. The last two hypotheses use balance and the plane
condition as explained after (10). -/
structure Incidence where
  cut : Nat
  changes : Nat
  even : cut % 2 = 0
  whole : cut = 0 → 2 ≤ changes
  two : cut = 2 → 1 ≤ changes

def variation (a : Incidence) := a.cut + 2*a.changes

theorem incidenceBound (a : Incidence) : 4 ≤ variation a := by
  obtain ⟨cut, changes, even, whole, two⟩ := a
  simp only [variation]
  omega

theorem incidenceSum (xs : List Incidence) :
    4*xs.length ≤ (xs.map variation).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := incidenceBound a
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem oneComponent (xs : List Incidence) (gap lengths N : Nat)
    (present : 0 < xs.length)
    (count : gap+lengths+2*N+(xs.map variation).sum = 4) :
    xs.length = 1 ∧ gap = 0 ∧ lengths = 0 ∧ N = 0 ∧ (xs.map variation).sum = 4 := by
  have := incidenceSum xs
  omega

/-- The new leaf has x=2, with a nonpositive signed length. -/
theorem leafLength (size attached χ : Int)
    (shape : (size = 3 ∧ χ = 1) ∨ (size = 4 ∧ χ = 0))
    (meets : attached = 2 ∨ attached = 3) :
    let b := attached-size
    let a := attached-2
    b ≤ 0 ∧ (a = 0 ∨ a = 1) ∧ 2+a+χ-b = 2*2 := by
  dsimp only
  omega

/-- Re-enter (1) with an additional vertex and edge. -/
theorem extraLeaf (xs : List Int) (m : Int) (v2 : xs.sum = m-1)
    (allZero : (xs.map cost).sum = 0) :
    (2::xs).sum = m+1 ∧ ((2::xs).map cost).sum = 2 := by
  rw [List.sum_cons, List.map_cons, List.sum_cons, allZero]
  have : cost 2 = 2 := by decide
  omega

end Jones.SparseTriangle
