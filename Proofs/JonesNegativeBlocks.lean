import Init.Grind

/-!
# Negative classes in different Seifert blocks

See notes/jones-negative-blocks.md for the geometry and for the
reduction to a collection of tridiagonal determinants.
-/

namespace Jones.NegativeBlocks

theorem costs (b k : Int) (evenCycle : (b+k) % 2 = 0) :
    (k-b-1 < 0 ↔ k ≤ b) ∧ (k-b-1 > 0 ↔ b < k) ∧
    (k-b-1 = -1 ↔ k = b) ∧ (k-b-1 = 1 ↔ k = b+2) := by
  omega

/-- Only directions independent modulo the active shortest cycles
can be counted. In the knot space of dimension 2g the quotient
of their orthogonal complement by their span has dimension 2g-2n. -/
theorem nextBound (g n d extra : Int) (space : extra ≤ 2*g-2*n) :
    n-2*g+d+extra ≤ -(n-d) := by omega

theorem equality (g n d extra : Int) (balanced : d ≤ n)
    (space : extra ≤ 2*g-2*n) (second : n-2*g+d+extra = 0)
    (first : d = n → g = n) :
    d = n ∧ g = n ∧ extra = 0 := by omega

/-- One step of the absolute determinant bound. -/
theorem grows (a b x y : Int) (diag : 2 ≤ a.natAbs)
    (unit : b.natAbs = 1) (prev : y.natAbs + 1 ≤ x.natAbs) :
    x.natAbs + 1 ≤ (a*x-b*y).natAbs := by
  have triangle := Int.natAbs_add_le (a*x-b*y) (b*y)
  rw [Int.sub_add_cancel, Int.natAbs_mul, Int.natAbs_mul b, unit, Nat.one_mul] at triangle
  have twice := Nat.mul_le_mul_right x.natAbs diag
  omega

/-- D j is the leading j-by-j determinant. The signs in the
recurrence may vary independently at every step. -/
theorem path (D a b : Nat → Int) (empty : D 0 = 1)
    (single : D 1 = a 0) (diag : ∀ i, 2 ≤ (a i).natAbs)
    (unit : ∀ i, (b i).natAbs = 1)
    (step : ∀ i, D (i+2) = a (i+1)*D (i+1) - b i*D i) (j : Nat) :
    j+1 ≤ (D j).natAbs ∧ (D j).natAbs + 1 ≤ (D (j+1)).natAbs := by
  induction j with
  | zero =>
    rw [empty, single]
    exact ⟨by decide, diag 0⟩
  | succ j ih =>
    constructor
    · omega
    · rw [step]
      exact grows _ _ _ _ (diag (j+1)) (unit j) ih.2

theorem combine (sizes : List Nat) :
    sizes.sum + 1 ≤ (sizes.map (fun x => x+1)).prod := by
  induction sizes with
  | nil => decide
  | cons n rest ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have h := Nat.mul_le_mul_left (n+1) ih
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h
    omega

theorem sharp (D : Nat → Int) (empty : D 0 = 1) (single : D 1 = 2)
    (step : ∀ i, D (i+2) = 2*D (i+1) - D i) (j : Nat) :
    D j = (j : Int)+1 ∧ D (j+1) = (j : Int)+2 := by
  induction j with
  | zero => exact ⟨empty, single⟩
  | succ j ih =>
    change D (j+1) = ((j+1 : Nat) : Int)+1 ∧ D (j+2) = ((j+1 : Nat) : Int)+2
    rw [step]
    omega

end Jones.NegativeBlocks
