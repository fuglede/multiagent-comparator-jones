import Init.Grind

/-!
# Short paths from a cycle edge outside the triangles

Numerical estimates of notes/jones-cycle-edge.md. All counts use
integers with 36 times a binomial coefficient written as a product.
-/

namespace Jones.CycleEdge
open Lean.Grind

def triples (c : Int) := 6*c*(c-1)*(c-2)

private theorem square (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  have hn : 0 ≤ -z := by omega
  have := Int.mul_nonneg hn hn
  grind

theorem subgraph (h n r s : Int) (independent : n-h+r ≤ s) :
    r-h+2 ≤ s-n+2 := by omega

theorem oneSide (a : Int) (ha : 1 ≤ a) :
    3 ≤ 66*a-48-15*a*a+triples a := by
  let x := a-1
  have sq := square (4*x-5)
  have pos : 0 ≤ 2*x*x-5*x+10 := by grind
  have prod := Int.mul_nonneg (show 0 ≤ x by omega) pos
  unfold triples
  dsimp [x] at prod
  grind

theorem middle (a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    6 ≤ 66*(a+b)-96-30*a*b+triples a+triples b := by
  have := oneSide a ha
  have := oneSide b hb
  have := square (a-b)
  grind

theorem many (A d Z : Int) (size : 5 ≤ d)
    (connected : 0 < A+Z) :
    0 < 6*A+36*d-180+6*Z := by omega

theorem four (A D : Int) (count : 0 ≤ D) (bound : A ≤ 3) (last : A = 3 → 1 ≤ D) :
    0 < 54-24*A+36*D := by omega

theorem oneBlock (c s p : Int) (common : 1 ≤ c) (size : 2 ≤ s)
    (paths : p ≤ s-2) :
    60*c+30*p-triples (c+1) < 18+36*s := by
  suffices 60*c-triples (c+1) ≤ 84 by omega
  by_cases h : c ≤ 2
  · have : c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl <;> decide
  have h₁ := Int.mul_nonneg (show 0 ≤ c-2 by omega) (show 0 ≤ c-2 by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ c-2 by omega) (show 0 ≤ c*c+2*c-7 by grind)
  unfold triples
  grind

theorem twoStep (c s : Int) (hc : 1 ≤ c) (size : 2 ≤ s) (rank : 2*c-2 ≤ s) :
    15*c*c-18 ≤ 6*s+30*(s-1)+triples c := by
  by_cases h : c = 1
  · subst c
    unfold triples
    omega
  have h₁ := square (c-2)
  have h₂ := Int.mul_nonneg h₁ (show 0 ≤ c-2 by omega)
  unfold triples
  grind

theorem twoBlocks (a b s t : Int) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : 2 ≤ s) (ht : 2 ≤ t) (ra : 2*a-2 ≤ s) (rb : 2*b-2 ≤ t) :
    30*a*b-triples a-triples b < 48+6*(s+t)+30*(s-1+t-1) := by
  have := twoStep a s ha hs ra
  have := twoStep b t hb ht rb
  have := square (a-b)
  grind

end Jones.CycleEdge
