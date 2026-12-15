import Init.Grind

/-!
# Spanning families one dimension below the Jones bound

See notes/jones-near-dimension.md for the Gauss sum and the graph argument.
Here we verify the dimension count, equality in the constant term estimate
and the sign expansion of the product on a coset.
-/

namespace Jones.NearDimension
open Lean.Grind

/-- p moving totals out of n. The projection to these totals has
codimension b. There are h distinct nonzero restrictions of rank k. -/
theorem dimensions (p n b g h k : Nat) (active : p ≤ n)
    (bound : n-p+b ≤ g+1) (span : 2*g ≤ k+b) (isotropic : k ≤ g)
    (generators : k ≤ h) (strict : h < b) :
    p = n ∧ b = g+1 ∧ (k = g ∨ k+1 = g) ∧ h ≤ g := by omega

theorem kernelDimension (n g k : Nat) (small : k+1 = g) :
    n-(g+1)-k = n-2*g := by omega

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
