import Init.Grind

/-!
Numerical lemmas for notes/jones-independent-triangles.md.
The graph and knot arguments supplying the inputs are paper proofs.
-/

namespace Jones.IndependentTriangles
open Lean.Grind

/-- 36 times the number of triples. -/
def triples (x : Int) : Int := 6*x*(x-1)*(x-2)

private theorem consecutive (x : Int) : 0 ≤ x*(x-1) := by
  by_cases h : 1 ≤ x
  · exact Int.mul_nonneg (by omega) (by omega)
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ 1-x by omega)
  grind

private theorem powers (x : Int) (h : 0 ≤ x) : 0 ≤ x*x ∧ 0 ≤ x*x*x :=
  ⟨Int.mul_nonneg h h, Int.mul_nonneg (Int.mul_nonneg h h) h⟩

private theorem single (x : Int) (h : 0 ≤ x) : 15*x*x-triples x ≤ 99 := by
  by_cases hx : x ≤ 3
  · have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨_, _⟩ := powers (x-4) (by omega)
  unfold triples
  grind

theorem periodEight (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    30*a*b-triples a-triples b ≤ 198 := by
  have := single a ha
  have := single b hb
  have := consecutive (a-b)
  have := consecutive (b-a)
  grind

theorem centralVertex (j : Int) (hj : 2 ≤ j) :
    0 ≤ 36*(j-1)+triples j-15*j*j+60 := by
  by_cases h : j = 2
  · subst j
    decide
  obtain ⟨_, _⟩ := powers (j-3) (by omega)
  unfold triples
  grind

theorem periodSeven (b r : Int) (hb : 2 ≤ b) :
    72 ≤ 168-54*b+triples (b+1)+(36-30*b)*r+15*r*(r-1) := by
  have := Int.mul_nonneg (consecutive (b-2)) (show 0 ≤ 2*b+5 by omega)
  have := consecutive (r-b+1)
  have := consecutive (b-r-1)
  unfold triples
  grind

theorem exclusiveDegree (d : Int) (h : 0 ≤ d) :
    12 ≤ 36+triples d-12*d := by
  by_cases hd : d ≤ 1
  · have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> decide
  obtain ⟨_, _⟩ := powers (d-2) (by omega)
  unfold triples
  grind

def cost (a c j : Int) : Int := triples j+(c-30*a)*j

/-- A nonnegative first difference at m, and a nonpositive one just
before it, give a minimum over nonnegative integers. -/
private theorem minimum (a c m j : Int) (hm : 2 ≤ m) (hj : 0 ≤ j)
    (lo : 18*(m-1)*(m-2)+c-30*a ≤ 0) (hi : 0 ≤ 18*m*(m-1)+c-30*a) :
    cost a c m ≤ cost a c j := by
  unfold cost triples
  by_cases h : j < m
  · have := Int.mul_nonneg (show 0 ≤ m-j by omega)
      (show 0 ≤ -(18*(m-1)*(m-2)+c-30*a) by omega)
    have := Int.mul_nonneg (consecutive (m-j)) (show 0 ≤ 6*(2*m+j-4) by omega)
    grind
  have := Int.mul_nonneg (show 0 ≤ j-m by omega) hi
  have := Int.mul_nonneg (consecutive (j-m)) (show 0 ≤ 6*(2*m+j-2) by omega)
  grind

private theorem base (a m n x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (lm : 18*(m-1)*(m-2)+66-30*a ≤ 0) (um : 0 ≤ 18*m*(m-1)+66-30*a)
    (ln : 18*(n-1)*(n-2)+102-30*a ≤ 0) (un : 0 ≤ 18*n*(n-1)+102-30*a)
    (b : 12 ≤ 36*a-78+triples a+cost a 102 n+cost a 66 m+cost a 102 n) :
    12 ≤ 36*a-78+triples a+cost a 102 x+cost a 66 y+cost a 102 z := by
  have := minimum a 102 n x hn hx ln un
  have := minimum a 66 m y hm hy lm um
  have := minimum a 102 n z hn hz ln un
  omega

private theorem nextCost (a c j : Int) (ha : 6 ≤ a) (hc : 66 ≤ c) :
    cost a c (min j a)-30*a ≤ cost (a+1) c j := by
  by_cases h : j ≤ a
  · rw [show min j a = j by omega]
    unfold cost
    grind
  rw [show min j a = a by omega]
  have := consecutive (a-3)
  have := Int.mul_nonneg (show 0 ≤ j-a by omega)
    (show 0 ≤ 18*a*(a-1)+c-30*(a+1) by grind)
  have := Int.mul_nonneg (consecutive (j-a)) (show 0 ≤ 6*(2*a+j-2) by omega)
  unfold cost triples
  grind

private theorem large (n : Nat) (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a : Int := 6+n
    12 ≤ 36*a-78+triples a+cost a 102 x+cost a 66 y+cost a 102 z := by
  induction n generalizing x y z with
  | zero =>
    exact base 6 4 3 x y z hx hy hz (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ n ih =>
    let a : Int := 6+n
    have ha : 6 ≤ a := by omega
    have hi := ih (min x a) (min y a) (min z a) (by omega) (by omega) (by omega)
    have := nextCost a 102 x ha (by decide)
    have := nextCost a 66 y ha (by decide)
    have := nextCost a 102 z ha (by decide)
    have := consecutive (a-5)
    have : 90*a ≤ 36+triples (a+1)-triples a := by unfold triples; grind
    change 12 ≤ 36*a-78+triples a+cost a 102 (min x a)+cost a 66 (min y a)+
      cost a 102 (min z a) at hi
    dsimp only
    rw [show (6 : Int) + ↑(Nat.succ n) = a+1 by omega]
    omega

theorem manyChoices (a x y z : Int) (ha : 4 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    12 ≤ 36*a-78+triples a+cost a 102 x+cost a 66 y+cost a 102 z := by
  by_cases h : a = 4
  · subst a
    exact base 4 3 2 x y z hx hy hz (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h5 : a = 5
  · subst a
    exact base 5 3 3 x y z hx hy hz (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h := large (a-6).toNat x y z hx hy hz
  dsimp only at h
  rwa [show (6 : Int) + ↑(a-6).toNat = a by omega] at h

theorem oppositeSide (a : Int) (ha : 4 ≤ a) :
    0 ≤ triples (a+1)-triples a-60*a+96 ∧
    0 ≤ triples (a+2)-triples a-120*a+132 := by
  have := consecutive (a-3)
  unfold triples
  grind

end Jones.IndependentTriangles
