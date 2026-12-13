import Init.Grind

/-!
# Leading coefficients for paths of ties in the indexed trace

See notes/four-strand-parabolic-gaps.md. These are arithmetic lemmas.
The identification of the trace terms with path matchings is on paper.
-/

namespace Jones.TL₄.Line.Gaps
open Lean.Grind

/-- Boundary cost for a chosen central coordinate. Each endpoint costs
one when its far letter is on that side of the reflection. -/
theorem merge_bound (d k s i a g merged : Int)
    (width : 3 ≤ d) (length : 2 ≤ k) (cost : s ≤ 2*(k-1))
    (base : k*(d+1) ≤ g) (lower : k*(d+1) + i - a - s ≤ g)
    (upper : merged ≤ 2*d ∨ merged ≤ 2*d + i - a) :
    merged ≤ g ∧ (merged = g →
      k = 2 ∧ s = 2 ∧ g = k*(d+1)+i-a-s ∧ merged = 2*d+i-a) := by
  have h := Int.mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ d-3 by omega)
  grind

/-- Weights of a pair of edges when suppressing their common vertex. -/
theorem double_gap (d a b c i j x y : Int) (middle : b ≤ 1)
    (left : d+1+i-a-b ≤ x) (right : d+1+j-b-c ≤ y)
    (tie : x+y = 2*d+i+j-a-c) :
    b = 1 ∧ x = d+1+i-a-b ∧ y = d+1+j-b-c := by omega

/-- The first coordinate counts signed matchings, weighting an uncovered
vertex by its label and a selected edge by -1. The second drops the head. -/
def continuants : List Int → Int × Int
  | [] => (1,0)
  | a :: l =>
    let p := continuants l
    (a*p.1-p.2,p.1)

theorem tail (z : Int) (last : 1 ≤ z) (l : List Int) (inside : ∀ i ∈ l, 2 ≤ i) :
    let p := continuants (l ++ [z])
    0 < p.2 ∧ p.2 ≤ p.1 ∧ (p.1 = p.2 ↔ z = 1 ∧ ∀ i ∈ l, i = 2) := by
  induction l with
  | nil => simp [continuants]; omega
  | cons a l ih =>
    have ha := inside a (by simp)
    obtain ⟨pos,le,eq⟩ := ih (fun i hi => inside i (List.mem_cons_of_mem _ hi))
    simp only [List.cons_append, continuants, List.forall_mem_cons]
    generalize continuants (l ++ [z]) = p at *
    have strict (h : 2 < a) : 2*p.1 < a*p.1 := by
      have := Int.mul_pos (show 0 < a-2 by omega) (show 0 < p.1 by omega)
      grind
    by_cases h : a = 2
    · subst a; grind
    · have := strict (by omega)
      omega

/-- A path with both endpoints of weight at least one, and all internal
weights at least two, can cancel in exactly one way. -/
theorem path_zero (a z : Int) (first : 1 ≤ a) (last : 1 ≤ z)
    (l : List Int) (inside : ∀ i ∈ l, 2 ≤ i) :
    (continuants (a :: (l ++ [z]))).1 = 0 ↔
      a = 1 ∧ z = 1 ∧ ∀ i ∈ l, i = 2 := by
  obtain ⟨pos,le,eq⟩ := tail z last l inside
  rw [continuants]
  dsimp only
  by_cases h : a = 1
  · subst a; grind
  · have := Int.mul_pos (show 0 < a-1 by omega)
      (show 0 < (continuants (l ++ [z])).1 by omega)
    grind

end Jones.TL₄.Line.Gaps
