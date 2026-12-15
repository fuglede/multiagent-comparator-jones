import Init.Grind

/-!
# Weighted face trees of polygon dissections

See notes/jones-polygon.md. We prove bounds for the recursive evaluations
of arbitrary trees. The identification with the Jones derivative and the
construction of the plane graph from a knot diagram are on paper.
-/

namespace Jones.Polygon
open Lean.Grind

theorem parallel (p q h k : Int) :
    (1-p)*(1-q)*h + (p*(1-q)+(1-p)*q)*k + p*q*(k+1) =
    (1-(p+q-p*q))*h + (p+q-p*q)*k + p*q := by grind

theorem series (p q h k : Int) :
    ((1-p)*(1-q)+p*(1-q)+(1-p)*q)*h + p*q*k =
    (1-p*q)*h + p*q*k := by grind

/-- t faces of total weight a. The contribution at the root is u,
and the sum of all contributions is f. Attach a child at the root. -/
inductive Evaluation : Nat → Int → Int → Int → Prop
  | start {a : Int} (weight : 2 ≤ a) : Evaluation 1 a a a
  | attach {t s : Nat} {a b u v f h : Int}
      (parent : Evaluation t a u f) (child : Evaluation s b v h) :
      Evaluation (t+s) (a+b) (u*(1-v)) (f-u+u*(1-v)+h)

theorem lower {t : Nat} {a u f : Int} (e : Evaluation t a u f) :
    (t%2 = 1 ∧ 2 ≤ u ∧ a ≤ f) ∨ (t%2 = 0 ∧ u ≤ -2 ∧ a ≤ f-2*u) := by
  induction e with
  | start w => omega
  | @attach t s a b u v f h _ _ l r =>
    rcases l with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases r with ⟨_, _, _⟩ | ⟨_, _, _⟩
    · have := Int.mul_nonneg (show 0 ≤ u-2 by omega) (show 0 ≤ v-2 by omega)
      right
      constructor
      · omega
      grind
    · have := Int.mul_nonneg (show 0 ≤ u-2 by omega) (show 0 ≤ -v by omega)
      left
      constructor
      · omega
      grind
    · have := Int.mul_nonneg (show 0 ≤ -u-2 by omega) (show 0 ≤ v-2 by omega)
      left
      constructor
      · omega
      grind
    · have := Int.mul_nonneg (show 0 ≤ -u-2 by omega) (show 0 ≤ -v by omega)
      right
      constructor
      · omega
      grind

theorem oddFaces {t : Nat} {a u f m o : Int} (e : Evaluation t a u f)
    (odd : t%2 = 1) (weight : m-1 ≤ a) (size : 3 ≤ m) (count : 0 ≤ o) :
    0 < 4*f-2*m+o := by
  have := lower e
  omega

/-- No leaf of weight two. The root only needs weight two once
it has a child. -/
inductive LargeLeaves : Int → Int → Prop
  | leaf {a : Int} (w : 4 ≤ a) : LargeLeaves a a
  | first {a v h : Int} (w : 2 ≤ a) (child : LargeLeaves v h) :
      LargeLeaves (a*(1-v)) (a*(1-v)+h)
  | more {u v f h : Int} (parent : LargeLeaves u f) (child : LargeLeaves v h) :
      LargeLeaves (u*(1-v)) (f-u+u*(1-v)+h)

theorem sameSign {u f : Int} (e : LargeLeaves u f) :
    (4 ≤ u ∧ 2 ≤ f ∧ f ≤ 2*(u-2)) ∨ (u ≤ -4 ∧ f ≤ -2 ∧ 2*(u+2) ≤ f) := by
  induction e with
  | leaf w => omega
  | @first a v h w _ r =>
    rcases r with ⟨_, _, _⟩ | ⟨_, _, _⟩
    · have := Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ v-1 by omega)
      right
      grind
    · have := Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ 1-v by omega)
      left
      grind
  | @more u v f h _ _ l r =>
    rcases l with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases r with ⟨_, _, _⟩ | ⟨_, _, _⟩
    · have := Int.mul_nonneg (show 0 ≤ u-4 by omega) (show 0 ≤ v-4 by omega)
      right
      grind
    · have := Int.mul_nonneg (show 0 ≤ u-4 by omega) (show 0 ≤ -v-4 by omega)
      left
      grind
    · have := Int.mul_nonneg (show 0 ≤ -u-4 by omega) (show 0 ≤ v-4 by omega)
      left
      grind
    · have := Int.mul_nonneg (show 0 ≤ -u-4 by omega) (show 0 ≤ -v-4 by omega)
      right
      grind

theorem evenFaces {t : Nat} {a u f m o : Int} (e : Evaluation t a u f)
    (ends : LargeLeaves u f) (even : t%2 = 0) (count : o < 2*m) :
    4*f-2*m+o < 0 := by
  have := lower e
  have := sameSign ends
  omega

theorem twoLeaves (u f : Int) :
    u*(1-2)*(1-2) = u ∧ f-u+u*(1-2)*(1-2)+2+2 = f+4 := by grind

theorem cancellation (t f s : Int) (steps : 2*s = t-f) :
    4*(f+4*s)-2*(2*t+1+4*s)+2 = 0 := by omega

end Jones.Polygon
