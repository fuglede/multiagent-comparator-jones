import Init.Grind

/-!
# The codimension gap for spanning Jones families

See notes/jones-near-dimension.md for the Gauss sum and the graph argument.
Here we verify the dimension count, equality in the constant term estimate
and the sign expansion of the product on a coset.
-/

namespace Jones.NearDimension
open Lean.Grind

/-- The direction lattice cannot contain the full cycle space
after reduction modulo two. -/
theorem cycleDimension (p b g k : Nat) (miss : p-b-k < p-2*g) :
    2*g < b+k := by omega

theorem dimensions (b g h k : Nat) (bound : b ≤ g+1)
    (miss : 2*g < k+b) (isotropic : k ≤ g)
    (generators : k ≤ h) (strict : h < b) :
    b = g+1 ∧ k = g ∧ h = g := by omega

/-- Each vector in D contributes -1 or 1 to the constant term
when the exponent vanishes, and 0 otherwise. The origin contributes 1. -/
theorem massBound (s : List Int) (small : ∀ x ∈ s, -1 ≤ x ∧ x ≤ 1) :
    -(s.length : Int) ≤ s.sum ∧ s.sum ≤ (s.length : Int) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have := small a (by simp)
    have := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, List.length_cons]
    omega

theorem equality (s : List Int) (small : ∀ x ∈ s, -1 ≤ x ∧ x ≤ 1)
    (full : 1+s.sum = 1+(s.length : Int) ∨ 1+s.sum = -(1+(s.length : Int))) :
    ∀ x ∈ s, x = 1 := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have first := small a (by simp)
    have rest : ∀ x ∈ t, -1 ≤ x ∧ x ≤ 1 := fun x hx => small x (List.mem_cons_of_mem _ hx)
    have := massBound t rest
    rw [List.sum_cons, List.length_cons] at full
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih rest (by omega) x hx

/-- Each entry gives the two signed monomial values after evaluation
and clearing a common power. Expand a product by binary choices. -/
def choices : List (Int × Int) → List Int
  | [] => [1]
  | (x,y) :: s => (choices s).map (x * ·) ++ (choices s).map (y * ·)

theorem scale (s : List Int) (x : Int) :
    (s.map (x * ·)).sum = x*s.sum := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    grind

theorem product (s : List (Int × Int)) :
    (choices s).sum = (s.map (fun p => p.1+p.2)).prod := by
  induction s with
  | nil => simp [choices]
  | cons a t ih =>
    obtain ⟨x, y⟩ := a
    simp only [choices, List.sum_append, scale, ih, List.map_cons, List.prod_cons]
    grind

theorem somePair (s : List (Int × Int)) (zero : (choices s).sum = 0) :
    ∃ p ∈ s, p.1+p.2 = 0 := by
  rw [product] at zero
  induction s with
  | nil => simp at zero
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons] at zero
    rcases Int.mul_eq_zero.mp zero with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨p, hp, eq⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, eq⟩

end Jones.NearDimension
