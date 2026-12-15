import Init.Grind

/-!
# Derivative bounds from pairs of positive neighbors

Checks the arithmetic of (3)–(6) in notes/jones-sparse-negative.md.
The directed graph counts, Gauss word and isotopy arguments are on paper.
-/

namespace Jones.SparseNegative
open Lean.Grind

/-- Twice the quantity f in the mixed-edge estimate. -/
def cost (r : Int) := r*(r-3)

theorem costBound (r : Int) : -2 ≤ cost r := by
  unfold cost
  by_cases le : r ≤ 1
  · have := Int.mul_nonneg (show 0 ≤ 1-r by omega) (show 0 ≤ 2-r by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ r-2 by omega)
    grind

theorem positiveVertex (h r s : Int) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (rmax : r ≤ h) (smax : s ≤ h) :
    0 ≤ 2*h+cost r+cost s+(if h = 1 ∧ r = 1 ∧ s = 1 then 2 else 0) ∧
    (2 ≤ h → r = 0 → 0 < 2*h+cost r+cost s) := by
  have := costBound r
  have := costBound s
  by_cases big : 2 ≤ h
  · have : cost 0 = 0 := by decide
    grind
  · have er : r = 0 ∨ r = 1 := by omega
    have es : s = 0 ∨ s = 1 := by omega
    rcases er with e | e <;> rcases es with f | f <;>
      subst r <;> subst s <;> unfold cost <;> omega

/-- Twice the sum assigned to a pair, before correcting duplications. -/
theorem signedPair (a c s b χ d : Int) (bit : χ^2 = χ)
    (total : a+c = s-b) (balance : (a-c)^2 = χ) (deficit : d = b-s-χ) :
    2*(2*s+χ+χ*(s-b))+2*(a^2+c^2-s-b) = d^2-2*d := by
  grind

/-- Use d=2k. The contribution d(d+2)/2 to (5) is 2k(k+1). -/
def gap (k : Int) := 2*k*(k+1)

theorem gapBound (k : Int) : 0 ≤ gap k ∧ (gap k = 0 ↔ k = 0 ∨ k = -1) := by
  unfold gap
  by_cases pos : 0 < k
  · have := Int.mul_pos (show 0 < 2*k by omega) (show 0 < k+1 by omega)
    omega
  by_cases neg : k < -1
  · have := Int.mul_pos (show 0 < -(2*k) by omega) (show 0 < -(k+1) by omega)
    grind
  have : k = 0 ∨ k = -1 := by omega
  rcases this with e | e <;> subst k <;> decide

def pairThird (k : Int) := 2*k^2-2*k

theorem sumIdentity (ks : List Int) :
    (ks.map pairThird).sum+4*ks.sum = (ks.map gap).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, pairThird, gap] at *
    grind

theorem sumBound (ks : List Int) :
    0 ≤ (ks.map gap).sum ∧
    ((ks.map gap).sum = 0 → ∀ k ∈ ks, k = 0 ∨ k = -1) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have bound := gapBound k
    rw [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun h j m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact bound.2.mp (by omega)
    · exact ih.2 (by omega) j m

/-- From the counts (4) and the positive bound on J to (5) and
the two possible negative lengths in the triangle-free equality case. -/
theorem comparison (ks : List Int) (m t v w mixed third : Int)
    (positive : 2*mixed ≤ third)
    (secondCount : 2*v = mixed-2*ks.sum-2*m)
    (thirdCount : third+(ks.map pairThird).sum-4*m-4*t ≤ w) :
    0 ≤ w-4*v+4*t ∧
    (w-4*v+4*t = 0 → third = 2*mixed ∧ ∀ k ∈ ks, k = 0 ∨ k = -1) := by
  have := sumIdentity ks
  have bound := sumBound ks
  exact ⟨by omega, fun h => ⟨by omega, bound.2 (by omega)⟩⟩

end Jones.SparseNegative
