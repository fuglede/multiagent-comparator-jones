import Init.Grind

/-!
# Chord heights for the graph on pairs

Local implications in notes/jones-chord-heights.md. The orientation,
interval table, graph counts and Jones formula are paper inputs.
-/

namespace Jones.ChordHeights
open Lean.Grind

/-- Step in traversal order. The first flag records reversal of the
triangle direction, the second a descent in the order of first visits. -/
def step (rev desc : Bool) : Int :=
  if rev then -(if desc then 1 else -2) else if desc then -2 else 1

theorem increment (rev desc : Bool) :
    step rev desc = 1 + (if rev then 1 else 0) - 3 * (if desc then 1 else 0) := by
  cases rev <;> cases desc <;> decide

theorem rim (k b : Int) (count : 0 ≤ b) (period : k+b-3*2 = 0) :
    k ≤ 6 ∧ (k = 4 → b = 2) ∧ (k = 5 → b = 1) := by omega

/-- The case with cT missing in word I. Letters denote checkerboard bits. -/
theorem firstCT (a b c A B T : Fin 2)
    (miss : c = T) (abig : A ≠ B) (atip : A ≠ T) (aside : a ≠ B)
    (bc : b = c → c = A) (ab : a = b → a = T) : False := by
  by_cases h : b = c <;> by_cases i : a = b <;> omega

/-- With bB missing, the equalities rule out word I and force dB
and deT as the supports covering dB and de in word II. -/
theorem missingBB (b c d e A B T : Fin 2)
    (miss : b = B) (abig : A ≠ B) (atip : A ≠ T) (ae : A ≠ e)
    (bc : b = c → c = A) (cd : c = d → d = B) :
    d = T ∧ d = B ∧ d = e ∧ c ≠ B := by
  by_cases h : b = c <;> by_cases i : c = d <;> omega

theorem squareBound (r w s₄ s₅ : Int) (wheels : 0 ≤ w)
    (charge : r ≤ 30*s₅ - 36*s₄ - 96*w)
    (fibers : s₅ ≤ 2*s₄) : r ≤ 12*s₅ := by omega

/-- Combine the old pentagons and the new length-two path. -/
theorem upper (m p s t q r D : Int)
    (common : 4 ≤ m) (paths : 0 ≤ p) (rank : m+p+1 ≤ s)
    (block : s ≤ t) (diamonds : s-1 ≤ q)
    (old : r ≤ 12*m*(m-1))
    (link : D ≤ r+60*m-18*m*(m-1)+30*p-48-6*t-30*q) :
    D ≤ -6*(m-2)*(m-3)-18-6*p ∧ D < 0 := by
  have := Int.mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ m-3 by omega)
  grind

end Jones.ChordHeights
