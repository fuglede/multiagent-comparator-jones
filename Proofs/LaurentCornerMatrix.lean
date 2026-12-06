import Proofs.IntegerLaurentRing
import Proofs.FourStrandTrace

/-!
# Leading coefficients of three-dimensional Laurent transfers

A transfer can have a single nonzero coefficient at its upper degree
bound. When the distinguished output and input match, such transfers
compose with a single leading coefficient. This permits an unbounded
word length without expanding the matrix product into paths.
-/

namespace Jones.LaurentCornerMatrix

open Lean.Grind SparseLaurent TL₄

abbrev Matrix (K : Type) := Fin 3 → Fin 3 → K

def mul [CommRing K] (a b : Matrix K) : Matrix K :=
  fun i j => a i 0*b 0 j+a i 1*b 1 j+a i 2*b 2 j

def trace [CommRing K] (a : Matrix K) : K := a 0 0+a 1 1+a 2 2

def identity [CommRing K] : Matrix K := fun i j => if i = j then 1 else 0

def scale [CommRing K] (c : K) (a : Matrix K) : Matrix K := fun i j => c*a i j

def diagonal [CommRing K] (weights : Fin 3 → K) : Matrix K :=
  fun i j => if i = j then weights i else 0

theorem mul_assoc [CommRing K] (a b c : Matrix K) : mul (mul a b) c = mul a (mul b c) := by
  funext i j
  simp only [mul]
  grind only

theorem trace_mul_comm [CommRing K] (a b : Matrix K) : trace (mul a b) = trace (mul b a) := by
  simp only [trace,mul]
  grind only

theorem identity_mul [CommRing K] (a : Matrix K) : mul identity a = a := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> simp [mul,identity] <;> grind

theorem mul_identity [CommRing K] (a : Matrix K) : mul a identity = a := by
  funext i j
  rcases fin_three j with rfl | rfl | rfl <;> simp [mul,identity] <;> grind

theorem diagonal_mul [CommRing K] (d : Fin 3 → K) (a : Matrix K) (i j : Fin 3) :
    mul (diagonal d) a i j = d i*a i j := by
  rcases fin_three i with rfl | rfl | rfl <;> simp [mul,diagonal] <;> grind

theorem mul_diagonal [CommRing K] (a : Matrix K) (d : Fin 3 → K) (i j : Fin 3) :
    mul a (diagonal d) i j = a i j*d j := by
  rcases fin_three j with rfl | rfl | rfl <;> simp [mul,diagonal] <;> grind

theorem scale_mul_left [CommRing K] (c : K) (a b : Matrix K) :
    mul (scale c a) b = scale c (mul a b) := by
  funext i j
  simp only [scale,mul]
  grind only

theorem scale_mul_right [CommRing K] (c : K) (a b : Matrix K) :
    mul a (scale c b) = scale c (mul a b) := by
  funext i j
  simp only [scale,mul]
  grind only

theorem trace_scale [CommRing K] (c : K) (a : Matrix K) : trace (scale c a) = c*trace a := by
  simp only [trace,scale]
  grind only

/-- The action of a three-dimensional matrix on a column. -/
def applyColumn [CommRing K] (m : Matrix K) (v : Column3 K) : Column3 K :=
  fun i => m i 0*v 0+m i 1*v 1+m i 2*v 2

theorem applyColumn_mul [CommRing K] (a b : Matrix K) (v : Column3 K) :
    applyColumn (mul a b) v = applyColumn a (applyColumn b v) := by
  funext i
  simp only [applyColumn,mul]
  grind only

theorem applyColumn_identity [CommRing K] (v : Column3 K) : applyColumn identity v = v := by
  funext i
  rcases fin_three i with rfl | rfl | rfl <;> simp [applyColumn,identity] <;> grind

theorem applyColumn_basis [CommRing K] (m : Matrix K) (j : Fin 3) :
    applyColumn m (supported j 1) = fun i => m i j := by
  funext i
  rcases fin_three j with rfl | rfl | rfl <;>
    simp [applyColumn,supported,Semiring.mul_one,Semiring.mul_zero,Semiring.add_zero] <;> grind only

private def burauGeneratorMatrix [CommRing K] (t ti : K) (c : Crossing 3) : Matrix K :=
  fun i j => burauGenerator t ti c (supported j 1) i

private theorem applyColumn_burauGenerator [CommRing K] (t ti : K) (c : Crossing 3) (v : Column3 K) :
    applyColumn (burauGeneratorMatrix t ti c) v = burauGenerator t ti c v := by
  funext i
  obtain ⟨index,s⟩ := c
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three index with rfl | rfl | rfl <;>
    cases s <;> simp [applyColumn,burauGeneratorMatrix,burauGenerator,supported] <;> grind

/-- The reduced Burau matrix of a four-strand word over a coefficient ring. -/
def burauMatrix [CommRing K] (t ti : K) : BraidWord 3 → Matrix K
  | [] => identity
  | c::w => mul (burauGeneratorMatrix t ti c) (burauMatrix t ti w)

theorem burauMatrix_append [CommRing K] (t ti : K) (u v : BraidWord 3) :
    burauMatrix t ti (u++v) = mul (burauMatrix t ti u) (burauMatrix t ti v) := by
  induction u with
  | nil => exact (identity_mul _).symm
  | cons c u ih => rw [List.cons_append,burauMatrix,ih,burauMatrix,mul_assoc]

private theorem applyColumn_burauMatrix [CommRing K] (t ti : K) (w : BraidWord 3) (v : Column3 K) :
    applyColumn (burauMatrix t ti w) v = burauWord t ti w v := by
  induction w with
  | nil => exact applyColumn_identity v
  | cons c w ih => rw [burauMatrix,applyColumn_mul,ih,applyColumn_burauGenerator,burauWord]

/-- Applying the matrix of one crossing recovers the Burau column update. -/
theorem burauMatrix_singleton_apply [CommRing K] (t ti : K) (c : Crossing 3) (v : Column3 K) :
    applyColumn (burauMatrix t ti [c]) v = burauGenerator t ti c v := by
  rw [applyColumn_burauMatrix]
  rfl

theorem burauMatrix_trace [CommRing K] (t ti : K) (w : BraidWord 3) :
    trace (burauMatrix t ti w) = standardBurauTrace t ti w := by
  simp only [trace,standardBurauTrace, ← applyColumn_burauMatrix,applyColumn_basis]

def eval (t : Parameter) (a : Matrix Laurent) : Matrix Rat := fun i j => (a i j).val t

theorem eval_mul (t : Parameter) (a b : Matrix Laurent) : eval t (mul a b) = mul (eval t a) (eval t b) := rfl

theorem eval_trace (t : Parameter) (a : Matrix Laurent) : (trace a).val t = trace (eval t a) := rfl

/-- The leading coefficients are supported in one row and nonzero at
the distinguished column in that row. -/
structure LeadingRow (a : Matrix Laurent) (degree : Int) (row col : Fin 3) : Prop where
  bound : ∀ i j, DegreeLE (a i j) degree
  offRow : ∀ i j, i ≠ row → laurentCoefficient (a i j) degree = 0
  nonzero : laurentCoefficient (a row col) degree ≠ 0

/-- A matrix whose only nonzero entry at degree `degree` is at `(row,col)`. -/
structure Corner (a : Matrix Laurent) (degree : Int) (row col : Fin 3) : Prop where
  bound : ∀ i j, DegreeLE (a i j) degree
  off : ∀ i j, i ≠ row ∨ j ≠ col → laurentCoefficient (a i j) degree = 0
  nonzero : laurentCoefficient (a row col) degree ≠ 0

/-- Entrywise upper degree bounds add under matrix multiplication. -/
theorem matrix_product_degreeLE {a b : Matrix Laurent} {d e : Int}
    (ha : ∀ i j, DegreeLE (a i j) d) (hb : ∀ i j, DegreeLE (b i j) e) (i j : Fin 3) :
    DegreeLE (mul a b i j) (d+e) :=
  (((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))).add ((ha i 2).mul (hb 2 j))

/-- At the sum of two entrywise degree bounds, the coefficient matrix
is the product of the two boundary coefficient matrices. -/
theorem matrix_product_coefficient {a b : Matrix Laurent} {d e : Int}
    (ha : ∀ i j, DegreeLE (a i j) d) (hb : ∀ i j, DegreeLE (b i j) e) (i j : Fin 3) :
    laurentCoefficient (mul a b i j) (d+e) =
      laurentCoefficient (a i 0) d*laurentCoefficient (b 0 j) e+
      laurentCoefficient (a i 1) d*laurentCoefficient (b 1 j) e+
      laurentCoefficient (a i 2) d*laurentCoefficient (b 2 j) e := by
  simp only [mul,laurentCoefficient_add,
    laurentCoefficient_mul_at_or_above (ha i _) (hb _ j) (Int.le_refl (d+e)),ite_true]

/-- In a product of leading-row transfers, only the distinguished middle
index contributes to the selected entry. -/
theorem LeadingRow.mul {a b : Matrix Laurent} {d e : Int} {i j k : Fin 3}
    (ha : LeadingRow a d i j) (hb : LeadingRow b e j k) : LeadingRow (mul a b) (d+e) i k := by
  constructor
  · intro l m
    exact (((ha.bound l 0).mul (hb.bound 0 m)).add ((ha.bound l 1).mul (hb.bound 1 m))).add
      ((ha.bound l 2).mul (hb.bound 2 m))
  · intro l m lne
    rw [matrix_product_coefficient ha.bound hb.bound,ha.offRow _ _ lne,ha.offRow _ _ lne,ha.offRow _ _ lne]
    simp
  · rw [matrix_product_coefficient ha.bound hb.bound]
    rcases fin_three j with rfl | rfl | rfl
    · rw [hb.offRow 1 k (by decide),hb.offRow 2 k (by decide)]
      simpa using Int.mul_ne_zero ha.nonzero hb.nonzero
    · rw [hb.offRow 0 k (by decide),hb.offRow 2 k (by decide)]
      simpa using Int.mul_ne_zero ha.nonzero hb.nonzero
    · rw [hb.offRow 0 k (by decide),hb.offRow 1 k (by decide)]
      simpa using Int.mul_ne_zero ha.nonzero hb.nonzero

/-- The distinguished diagonal entry determines the leading trace coefficient. -/
theorem LeadingRow.trace {a : Matrix Laurent} {d : Int} {i : Fin 3} (ha : LeadingRow a d i i) :
    DegreeLE (trace a) d ∧ laurentCoefficient (trace a) d ≠ 0 := by
  refine ⟨((ha.bound 0 0).add (ha.bound 1 1)).add (ha.bound 2 2),?_⟩
  simp only [LaurentCornerMatrix.trace,laurentCoefficient_add]
  rcases fin_three i with rfl | rfl | rfl
  · rw [ha.offRow 1 1 (by decide),ha.offRow 2 2 (by decide)]
    simpa using ha.nonzero
  · rw [ha.offRow 0 0 (by decide),ha.offRow 2 2 (by decide)]
    simpa using ha.nonzero
  · rw [ha.offRow 0 0 (by decide),ha.offRow 1 1 (by decide)]
    simpa using ha.nonzero

/-- Corner transfers compose at the sum of their degrees when their
middle indices agree. -/
theorem Corner.mul {a b : Matrix Laurent} {d e : Int} {i j k : Fin 3}
    (ha : Corner a d i j) (hb : Corner b e j k) : Corner (mul a b) (d+e) i k := by
  constructor
  · intro l m
    exact ((ha.bound l 0).mul (hb.bound 0 m)).add
      ((ha.bound l 1).mul (hb.bound 1 m)) |>.add ((ha.bound l 2).mul (hb.bound 2 m))
  · intro l m outside
    rw [matrix_product_coefficient ha.bound hb.bound]
    rcases outside with lne | mne
    · rw [ha.off _ _ (.inl lne),ha.off _ _ (.inl lne),ha.off _ _ (.inl lne)]
      simp
    · rw [hb.off _ _ (.inr mne),hb.off _ _ (.inr mne),hb.off _ _ (.inr mne)]
      simp
  · rw [matrix_product_coefficient ha.bound hb.bound]
    rcases fin_three j with rfl | rfl | rfl
    · rw [ha.off i 1 (.inr (by decide)),ha.off i 2 (.inr (by decide))]
      simpa using Int.mul_ne_zero ha.nonzero hb.nonzero
    · rw [ha.off i 0 (.inr (by decide)),ha.off i 2 (.inr (by decide))]
      simpa using Int.mul_ne_zero ha.nonzero hb.nonzero
    · rw [ha.off i 0 (.inr (by decide)),ha.off i 1 (.inr (by decide))]
      simpa using Int.mul_ne_zero ha.nonzero hb.nonzero

/-- The diagonal corner contributes a nonzero leading trace coefficient. -/
theorem Corner.trace {a : Matrix Laurent} {d : Int} {i : Fin 3} (ha : Corner a d i i) :
    DegreeLE (trace a) d ∧ laurentCoefficient (trace a) d ≠ 0 := by
  refine ⟨((ha.bound 0 0).add (ha.bound 1 1)).add (ha.bound 2 2),?_⟩
  simp only [LaurentCornerMatrix.trace,laurentCoefficient_add]
  rcases fin_three i with rfl | rfl | rfl
  · rw [ha.off 1 1 (.inr (by decide)),ha.off 2 2 (.inr (by decide))]
    simpa using ha.nonzero
  · rw [ha.off 0 0 (.inr (by decide)),ha.off 2 2 (.inr (by decide))]
    simpa using ha.nonzero
  · rw [ha.off 0 0 (.inr (by decide)),ha.off 1 1 (.inr (by decide))]
    simpa using ha.nonzero

private theorem monomial_bound (d : Int) : DegreeLE (monomial d) d :=
  degreeLE_ofPolynomial fun term mem => by simp at mem; simp [mem]

private theorem monomial_coefficient (d : Int) : laurentCoefficient (monomial d) d = 1 := by
  simp [monomial,laurentCoefficient_ofPolynomial,coefficient]

/-- Monomials on the left and right shift a matrix entry's upper bound
and leave the coefficient at the shifted bound unchanged. -/
theorem weighted_coefficient_at_bound (a : Matrix Laurent) (left right : Fin 3 → Int)
    (degree : Int) (i j : Fin 3) (bounded : DegreeLE (a i j) (degree-left i-right j)) :
    let weighted := mul (mul (diagonal (fun l => monomial (left l))) a)
      (diagonal (fun m => monomial (right m)))
    DegreeLE (weighted i j) degree ∧
      laurentCoefficient (weighted i j) degree = laurentCoefficient (a i j) (degree-left i-right j) := by
  dsimp only
  rw [mul_diagonal,diagonal_mul]
  have align : left i+(degree-left i-right j)+right j=degree := by omega
  have bound := ((monomial_bound (left i)).mul bounded).mul (monomial_bound (right j))
  refine ⟨align ▸ bound,?_⟩
  have coefficient : laurentCoefficient (monomial (left i)*a i j*monomial (right j))
      (left i+(degree-left i-right j)+right j) = laurentCoefficient (a i j) (degree-left i-right j) := by
    rw [laurentCoefficient_mul_at_or_above ((monomial_bound (left i)).mul bounded) (monomial_bound (right j))
          (Int.le_refl _),ite_eq_left rfl,monomial_coefficient,
      laurentCoefficient_mul_at_or_above (monomial_bound (left i)) bounded (Int.le_refl _),ite_eq_left rfl,
      monomial_coefficient]
    simp
  rwa [align] at coefficient

/-- With independent upper bounds for each entry, row and column weights
can isolate a leading row without requiring strict column loss. -/
theorem leadingRow_of_diagonal_weights
    (a : Matrix Laurent) (left right : Fin 3 → Int) (i j : Fin 3) (upper : Fin 3 → Fin 3 → Int) (d : Int)
    (bounded : ∀ l m, DegreeLE (a l m) (upper l m))
    (cornerBound : DegreeLE (a i j) d) (cornerCoeff : laurentCoefficient (a i j) d ≠ 0)
    (gap : ∀ l m, left l+upper l m+right m ≤ left i+d+right j-(if l = i then 0 else 1)) :
    LeadingRow (mul (mul (diagonal (fun l => monomial (left l))) a)
      (diagonal (fun m => monomial (right m)))) (left i+d+right j) i j := by
  have entry (l m : Fin 3) :
      DegreeLE (monomial (left l)*a l m*monomial (right m)) (left l+upper l m+right m) :=
    ((monomial_bound _).mul (bounded l m)).mul (monomial_bound _)
  constructor
  · intro l m
    rw [mul_diagonal,diagonal_mul]
    apply (entry l m).mono
    have bound := gap l m
    split at bound <;> omega
  · intro l m off
    rw [mul_diagonal,diagonal_mul]
    apply entry l m
    have bound := gap l m
    rw [ite_eq_right off] at bound
    omega
  · rw [mul_diagonal,diagonal_mul,
      laurentCoefficient_mul_at_or_above ((monomial_bound _).mul cornerBound) (monomial_bound _) (Int.le_refl _),
      ite_eq_left rfl,monomial_coefficient,
      laurentCoefficient_mul_at_or_above (monomial_bound _) cornerBound (Int.le_refl _)]
    simpa [monomial_coefficient] using cornerCoeff

/-- Weighting the rows and columns by monomials isolates a corner when
one row and one column beat their alternatives by the edge's degree range. -/
theorem corner_of_diagonal_weights
    (a : Matrix Laurent) (left right : Fin 3 → Int) (i j : Fin 3) (upper d : Int)
    (bounded : ∀ l m, DegreeLE (a l m) upper)
    (cornerBound : DegreeLE (a i j) d) (cornerCoeff : laurentCoefficient (a i j) d ≠ 0)
    (leftGap : ∀ l, l ≠ i → left l+upper < left i+d)
    (rightGap : ∀ m, m ≠ j → right m+upper < right j+d)
    (leftMax : ∀ l, left l ≤ left i) (rightMax : ∀ m, right m ≤ right j) :
    Corner (mul (mul (diagonal (fun l => monomial (left l))) a)
      (diagonal (fun m => monomial (right m)))) (left i+d+right j) i j := by
  have entry (l m : Fin 3) :
      DegreeLE (monomial (left l)*a l m*monomial (right m)) (left l+upper+right m) :=
    ((monomial_bound _).mul (bounded l m)).mul (monomial_bound _)
  have outside (l m : Fin 3) (h : l ≠ i ∨ m ≠ j) :
      left l+upper+right m < left i+d+right j := by
    rcases h with lne | mne
    · have := leftGap l lne
      have := rightMax m
      omega
    · have := rightGap m mne
      have := leftMax l
      omega
  constructor
  · intro l m
    rw [mul_diagonal,diagonal_mul]
    by_cases li : l = i <;> by_cases mj : m = j
    · subst l; subst m
      exact ((monomial_bound _).mul cornerBound).mul (monomial_bound _)
    · exact (entry l m).mono (by have := outside l m (.inr mj); omega)
    · exact (entry l m).mono (by have := outside l m (.inl li); omega)
    · exact (entry l m).mono (by have := outside l m (.inl li); omega)
  · intro l m h
    rw [mul_diagonal,diagonal_mul]
    exact entry l m _ (outside l m h)
  · rw [mul_diagonal,diagonal_mul,
      laurentCoefficient_mul_at_or_above ((monomial_bound _).mul cornerBound) (monomial_bound _) (Int.le_refl _),
      ite_eq_left rfl,monomial_coefficient,
      laurentCoefficient_mul_at_or_above (monomial_bound _) cornerBound (Int.le_refl _)]
    simpa [monomial_coefficient] using cornerCoeff

end Jones.LaurentCornerMatrix
