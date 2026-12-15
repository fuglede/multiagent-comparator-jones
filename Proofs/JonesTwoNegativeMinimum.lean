import Init.Grind

/-!
# Two negative crossings

See notes/jones-two-negative-minimum.md. We check the extremal count
after the directed graph estimates. The Gauss diagram formula and
the characterization of the plane diagrams are on paper.
-/

namespace Jones.TwoNegativeMinimum
open Lean.Grind

def goalValue (n : Int) := 2*n-2*n*n

/-- Twice the local outdegree bound in (2). -/
theorem degreeBound (d : Int) : 2*d-d*(d-1) ≤ 2 := by
  by_cases le : d ≤ 1
  · have := Int.mul_nonneg (show 0 ≤ 1-d by omega) (show 0 ≤ 2-d by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ d-2 by omega)
    grind

/-- Twice the local bound for a vertex in the doubly covered graph. -/
theorem doubleBound (d : Int) : d-d*(d-1) ≤ 1 := by
  have := Int.sq_nonneg (d-1)
  grind

/-- The gap when an unlinked negative fails to see every positive. -/
theorem missed (n k : Int) (size : 2 ≤ n) (nonneg : 0 ≤ k) (lt : k < n) :
    2*n-2 ≤ n*(n-1)-k*(k-1) := by
  have := Int.mul_nonneg (show 0 ≤ n-1-k by omega) (show 0 ≤ n-2+k by omega)
  grind

/-- p=2n at least six. H,U are nonnegative counts, R-T is bounded
by 2n in general and n when one negative sees all positives. -/
theorem unlinked (n k l H U R T v : Int) (size : 3 ≤ n)
    (k0 : 0 ≤ k) (l0 : 0 ≤ l) (kl : k ≤ l) (ln : l ≤ n)
    (miss : k < n) (h : 0 ≤ H) (u : 0 ≤ U) (cost : R-T ≤ 2*n)
    (full : l = n → R-T ≤ n)
    (value : v = T+U-R+H-k*(k-1)-l*(l-1)) : goalValue n < v := by
  have hk := missed n k (by omega) k0 miss
  unfold goalValue
  by_cases eq : l = n
  · have := full eq
    subst l
    grind
  · have := missed n l (by omega) l0 (by omega)
    grind

theorem linkedDeficit (n k : Int) (size : 3 ≤ n) (k1 : 1 ≤ k) (kn : k ≤ n) :
    n-1+2*(n-k) ≤ n*(n-1)-(k-1)^2 := by
  have := Int.mul_nonneg (show 0 ≤ n-k by omega) (show 0 ≤ n+k-4 by omega)
  grind

theorem linked (n k l H U R T v : Int) (size : 3 ≤ n)
    (k1 : 1 ≤ k) (kn : k ≤ n) (l1 : 1 ≤ l) (ln : l ≤ n)
    (common : 2*k+2*l-2-2*n ≤ H) (u : 0 ≤ U) (cost : R-T ≤ 2*n)
    (value : v = T+U-R-1+H-(k-1)^2-(l-1)^2) : goalValue n < v := by
  have hk := linkedDeficit n k size k1 kn
  have hl := linkedDeficit n l size l1 ln
  unfold goalValue
  grind

/-- At each positive vertex count edges in R and edges outside R. -/
structure Vertex where
  d : Int
  u : Int
  d0 : 0 ≤ d
  u0 : 0 ≤ u
  even : (d+u)%2 = 0

def contribution (a : Vertex) := a.d*(a.d-2)+a.u

def sharp (a : Vertex) : Prop :=
  (a.d = 0 ∧ a.u = 0) ∨ (a.d = 1 ∧ a.u = 1) ∨ (a.d = 2 ∧ a.u = 0)

theorem localBound (a : Vertex) :
    0 ≤ contribution a ∧ (contribution a = 0 → sharp a) := by
  obtain ⟨d,u,hd,hu,he⟩ := a
  simp only [contribution, sharp]
  by_cases small : d ≤ 2
  · have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with e | e | e <;> subst d <;> omega
  · have := Int.mul_pos (show 0 < d by omega) (show 0 < d-2 by omega)
    omega

theorem sumBound (a : List Vertex) : 0 ≤ (a.map contribution).sum := by
  induction a with
  | nil => simp
  | cons v t ih =>
    have := (localBound v).1
    rw [List.map_cons, List.sum_cons]
    omega

/-- Equation (6) and its equality case with no restriction on n. -/
theorem universal (n v H : Int) (a : List Vertex) (h : 0 ≤ H)
    (count : 2*H+(a.map contribution).sum ≤ 2*(v-goalValue n)) :
    goalValue n ≤ v ∧ (v = goalValue n → H = 0 ∧ ∀ x ∈ a, sharp x) := by
  have := sumBound a
  refine ⟨by omega, fun e => ⟨by omega, ?_⟩⟩
  induction a with
  | nil => simp
  | cons x t ih =>
    have bound := localBound x
    have tail := sumBound t
    rw [List.map_cons, List.sum_cons] at count
    intro y member
    rcases List.mem_cons.mp member with rfl | m
    · exact bound.2 (by omega)
    · exact ih (by omega) tail y m

end Jones.TwoNegativeMinimum
