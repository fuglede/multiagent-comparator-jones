import Proofs.FiveStrandTracePowers

/-!
# Five-strand reduced Burau determinant at minus one

The second exterior action splits into a trivial line and the one-through
Temperley–Lieb action. The third exterior action is equivalent to reduced
Burau itself. Expanding the determinant gives the same trace combination
as the five-strand Jones equation at parameter minus one.
-/

namespace Jones.TL₅

open Lean.Grind FiniteRingSum MatrixTraceDerivatives

private abbrev Matrix (n : Nat) := SqMatrix (Fin n) Rat
private abbrev finSum {n : Nat} (f : Fin n → Rat) := sumOver (List.finRange n) f
private abbrev mul {n : Nat} := matrixMul (K := Rat) (List.finRange n)
private abbrev traceM {n : Nat} := matrixTrace (K := Rat) (List.finRange n)
private def eye (n : Nat) : Matrix n := fun i j => if i = j then 1 else 0

private theorem mul_assoc {n : Nat} (a b c : Matrix n) :
    mul (mul a b) c = mul a (mul b c) := by
  funext i j
  change sumOver _ (fun l => sumOver (List.finRange n) (fun k => a i k*b k l)*c l j) =
    sumOver _ (fun k => a i k*sumOver (List.finRange n) (fun l => b k l*c l j))
  simp only [← sumOver_mul, ← Rat.mul_comm (sumOver _ _)]
  rw [sumOver_swap]
  congr 1
  funext k
  congr 1
  funext l
  grind only

private theorem trace_mul_comm {n : Nat} (a b : Matrix n) :
    traceM (mul a b) = traceM (mul b a) := by
  change sumOver (List.finRange n) (fun i => sumOver (List.finRange n) (fun j => a i j*b j i)) =
    sumOver (List.finRange n) (fun i => sumOver (List.finRange n) (fun j => b i j*a j i))
  rw [sumOver_swap]
  congr 1
  funext i
  congr 1
  funext j
  exact Rat.mul_comm _ _

private theorem eye_mul {n : Nat} (a : Matrix n) : mul (eye n) a = a := by
  funext i j
  simp only [matrixMul, eye]
  have entry (k : Fin n) : (if i = k then (1 : Rat) else 0)*a k j =
      if k = i then a k j else 0 := by
    by_cases h : k = i <;> simp [h, eq_comm (a := i)]
  simp only [entry, sumOver_single _ _ _ (List.nodup_finRange _), List.mem_finRange, ite_true]

private theorem mul_eye {n : Nat} (a : Matrix n) : mul a (eye n) = a := by
  funext i j
  simp only [matrixMul, eye]
  have entry (k : Fin n) : a i k*(if k = j then (1 : Rat) else 0) =
      if k = j then a i k else 0 := by
    split <;> simp
  simp only [entry, sumOver_single _ _ _ (List.nodup_finRange _), List.mem_finRange, ite_true]

private theorem trace_of_intertwines {n : Nat} (a b s si : Matrix n)
    (h : mul a s = mul s b) (rightInverse : mul s si = eye n)
    (leftInverse : mul si s = eye n) : traceM a = traceM b := by
  have conjugate := congrArg (fun m => mul m si) h
  rw [mul_assoc, rightInverse, mul_eye, mul_assoc] at conjugate
  rw [conjugate, trace_mul_comm s, mul_assoc, leftInverse, mul_eye]

private theorem finSum4 (f : Fin 4 → Rat) : sumOver (List.finRange 4) f = sum4 f := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  simp only [sum4]
  grind only
private theorem finSum6 (f : Fin 6 → Rat) :
    sumOver (List.finRange 6) f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) = _
  grind only

private def pairs : Fin 6 → Fin 4 × Fin 4 := fun i =>
  (#[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : Array (Fin 4 × Fin 4))[i.val]!

private def minor2 (a : Matrix 4) (p q : Fin 4 × Fin 4) : Rat :=
  a p.1 q.1*a p.2 q.2-a p.1 q.2*a p.2 q.1

/-- The six-by-six matrix of two-by-two minors, ordered by increasing index pairs. -/
def exteriorSquare (a : Fin 4 → Fin 4 → Rat) : Fin 6 → Fin 6 → Rat :=
  fun i j => minor2 a (pairs i) (pairs j)

private theorem wedge_mul (a b : Matrix 4) :
    exteriorSquare (mul a b) = mul (exteriorSquare a) (exteriorSquare b) := by
  funext i j
  simp only [exteriorSquare, minor2, matrixMul]
  rw [finSum6]
  simp only [finSum4, sum4]
  change _ =
    (a (pairs i).1 0*a (pairs i).2 1-a (pairs i).1 1*a (pairs i).2 0)*
      (b 0 (pairs j).1*b 1 (pairs j).2-b 0 (pairs j).2*b 1 (pairs j).1) +
    (a (pairs i).1 0*a (pairs i).2 2-a (pairs i).1 2*a (pairs i).2 0)*
      (b 0 (pairs j).1*b 2 (pairs j).2-b 0 (pairs j).2*b 2 (pairs j).1) +
    (a (pairs i).1 0*a (pairs i).2 3-a (pairs i).1 3*a (pairs i).2 0)*
      (b 0 (pairs j).1*b 3 (pairs j).2-b 0 (pairs j).2*b 3 (pairs j).1) +
    (a (pairs i).1 1*a (pairs i).2 2-a (pairs i).1 2*a (pairs i).2 1)*
      (b 1 (pairs j).1*b 2 (pairs j).2-b 1 (pairs j).2*b 2 (pairs j).1) +
    (a (pairs i).1 1*a (pairs i).2 3-a (pairs i).1 3*a (pairs i).2 1)*
      (b 1 (pairs j).1*b 3 (pairs j).2-b 1 (pairs j).2*b 3 (pairs j).1) +
    (a (pairs i).1 2*a (pairs i).2 3-a (pairs i).1 3*a (pairs i).2 2)*
      (b 2 (pairs j).1*b 3 (pairs j).2-b 2 (pairs j).2*b 3 (pairs j).1)
  grind only


private def transpose {n : Nat} (a : Matrix n) : Matrix n := fun i j => a j i

private theorem transpose_mul {n : Nat} (a b : Matrix n) :
    transpose (mul a b) = mul (transpose b) (transpose a) := by
  funext i j
  simp only [transpose, matrixMul, Rat.mul_comm]

private def withTrivial (a : Matrix 5) : Matrix 6 :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (a i))

private theorem sum_succ {n : Nat} (f : Fin (n+1) → Rat) :
    finSum f = f 0 + finSum (fun i => f i.succ) := by
  simp only [finSum, List.finRange_succ, sumOver, List.foldr_cons, List.foldr_map]

private theorem block_mul (a b : Matrix 5) :
    withTrivial (mul a b) = mul (withTrivial a) (withTrivial b) := by
  funext i j
  change withTrivial (mul a b) i j = finSum (fun k => withTrivial a i k * withTrivial b k j)
  rw [sum_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [withTrivial, finSum, matrixMul, Rat.add_zero, Rat.zero_add, sumOver_zero]

private theorem block_trace (a : Matrix 5) : traceM (withTrivial a) = 1 + traceM a := by
  change finSum (fun i => withTrivial a i i) = _
  rw [sum_succ]
  simp [withTrivial, matrixTrace]

private def fromTable {n : Nat} (table : Array (Array Rat)) : Matrix n :=
  fun i j => (table[i.val]!)[j.val]!

private def basis : Matrix 6 := fromTable
  #[#[1,0,0,1,0,0],#[0,1,0,0,0,0],#[1,0,-1,0,0,0],
    #[0,0,0,-1,0,-1],#[0,0,0,0,-1,0],#[1,0,0,0,0,1]]

private def inverseBasis : Matrix 6 :=
  let half : Rat := 1/2
  fromTable
    #[#[half,0,0,half,0,half],#[0,1,0,0,0,0],#[half,0,-1,half,0,half],
      #[half,0,0,-half,0,-half],#[0,0,0,0,-1,0],#[-half,0,0,-half,0,half]]

private def toTable {n : Nat} (a : Matrix n) : Array (Array Rat) :=
  Array.ofFn fun i => Array.ofFn fun j => a i j

private theorem readArray {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Array.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem from_toTable {n : Nat} (a : Matrix n) : fromTable (toTable a) = a := by
  funext i j
  simp only [fromTable, toTable, readArray]

private theorem table_inj {n : Nat} {a b : Matrix n} (h : toTable a = toTable b) : a = b := by
  rw [← from_toTable a, ← from_toTable b, h]

private theorem basis_inverse : mul basis inverseBasis = eye 6 := by
  apply table_inj
  decide +kernel

private theorem inverse_basis : mul inverseBasis basis = eye 6 := by
  apply table_inj
  decide +kernel

/-- At parameter minus one, the four-dimensional reduced Burau matrix. -/
def burauMinusOne (w : BraidWord 4) : Fin 4 → Fin 4 → Rat := burauWordMatrix (-1) (-1) w

private def throughMinusOne (w : BraidWord 4) : Matrix 5 :=
  transpose (throughWordMatrix (-1) (-1) w)

private theorem checkedWedgeGenerator (c : Crossing 4) :
    mul (exteriorSquare (burauMinusOne [c])) basis =
      mul basis (withTrivial (throughMinusOne [c])) := by
  apply table_inj
  obtain ⟨index, sign⟩ := c
  rcases fin_four index with rfl | rfl | rfl | rfl <;> cases sign <;> decide +kernel

private theorem checkedWedgeEmpty :
    mul (exteriorSquare (burauMinusOne [])) basis =
      mul basis (withTrivial (throughMinusOne [])) := by
  apply table_inj
  decide +kernel

private theorem wedge_intertwines (w : BraidWord 4) :
    mul (exteriorSquare (burauMinusOne w)) basis =
      mul basis (withTrivial (throughMinusOne w)) := by
  induction w with
  | nil => exact checkedWedgeEmpty
  | cons c w ih =>
    have b : burauMinusOne (c :: w) = mul (burauMinusOne [c]) (burauMinusOne w) :=
      burauWordMatrix_append (-1) (-1) [c] w
    have t : throughMinusOne (c :: w) = mul (throughMinusOne [c]) (throughMinusOne w) := by
      change transpose (throughWordMatrix (-1) (-1) ([c] ++ w)) = _
      rw [throughWordMatrix_append, transpose_mul]
      rfl
    rw [b, t, wedge_mul, mul_assoc, ih, ← mul_assoc, checkedWedgeGenerator, mul_assoc, block_mul]

/-- At parameter minus one, the second exterior trace is the one-through trace
plus the trace of a trivial line for every five-strand braid word. -/
theorem exteriorSquare_burauMinusOne_trace (w : BraidWord 4) :
    matrixTrace (List.finRange 6) (exteriorSquare (burauMinusOne w)) =
      1 + oneThroughLaurentTrace (-1 : Rat) (-1) w := by
  change traceM (exteriorSquare (burauMinusOne w)) = _
  rw [trace_of_intertwines _ _ _ _ (wedge_intertwines w) basis_inverse inverse_basis, block_trace]
  change 1 + traceM (throughWordMatrix (-1 : Rat) (-1) w) = _
  exact congrArg (1 + ·) (throughWordMatrix_trace (-1 : Rat) (-1) w)

private def det3 (a : Matrix 3) : Rat :=
  a 0 0*(a 1 1*a 2 2-a 1 2*a 2 1) -
  a 0 1*(a 1 0*a 2 2-a 1 2*a 2 0) +
  a 0 2*(a 1 0*a 2 1-a 1 1*a 2 0)

private def triples (i : Fin 4) (j : Fin 3) : Fin 4 :=
  (#[#[0,1,2], #[0,1,3], #[0,2,3], #[1,2,3]][i.val]!)[j.val]!

private def exteriorCube (a : Matrix 4) : Matrix 4 :=
  fun i j => det3 (fun r c => a (triples i r) (triples j c))

private theorem cauchyBinet3 (a : Fin 3 → Fin 4 → Rat) (b : Fin 4 → Fin 3 → Rat) :
    det3 (fun i j => sum4 (fun k => a i k * b k j)) =
      sum4 (fun t => det3 (fun i j => a i (triples t j)) * det3 (fun i j => b (triples t i) j)) := by
  simp only [det3, sum4]
  simp [triples]
  grind only

private theorem exteriorCube_mul (a b : Matrix 4) :
    exteriorCube (mul a b) = mul (exteriorCube a) (exteriorCube b) := by
  funext i j
  simp only [exteriorCube, matrixMul, finSum4]
  exact cauchyBinet3 (fun r k => a (triples i r) k) (fun k c => b k (triples j c))

-- Wedging a vector with e₀∧e₁ + e₀∧e₃ + e₂∧e₃ gives this basis map.
private def cubeBasis : Matrix 4 :=
  fromTable #[#[0,0,1,0],#[0,-1,0,1],#[1,0,-1,0],#[0,1,0,0]]

private def inverseCubeBasis : Matrix 4 :=
  fromTable #[#[1,0,1,0],#[0,0,0,1],#[1,0,0,0],#[0,1,0,1]]

private theorem cubeBasis_inverse : mul cubeBasis inverseCubeBasis = eye 4 := by
  apply table_inj
  decide +kernel

private theorem inverse_cubeBasis : mul inverseCubeBasis cubeBasis = eye 4 := by
  apply table_inj
  decide +kernel

private theorem cubeGenerator (c : Crossing 4) :
    mul (exteriorCube (burauMinusOne [c])) cubeBasis =
      mul cubeBasis (burauMinusOne [c]) := by
  apply table_inj
  obtain ⟨index, sign⟩ := c
  rcases fin_four index with rfl | rfl | rfl | rfl <;> cases sign <;> decide +kernel

private theorem cube_intertwines (w : BraidWord 4) :
    mul (exteriorCube (burauMinusOne w)) cubeBasis =
      mul cubeBasis (burauMinusOne w) := by
  induction w with
  | nil =>
    apply table_inj
    decide +kernel
  | cons c w ih =>
    have b : burauMinusOne (c :: w) = mul (burauMinusOne [c]) (burauMinusOne w) :=
      burauWordMatrix_append (-1) (-1) [c] w
    rw [b, exteriorCube_mul, mul_assoc, ih, ← mul_assoc, cubeGenerator, mul_assoc]

private theorem cube_trace (w : BraidWord 4) :
    traceM (exteriorCube (burauMinusOne w)) = traceM (burauMinusOne w) := by
  exact trace_of_intertwines _ _ _ _ (cube_intertwines w) cubeBasis_inverse inverse_cubeBasis

/-- Determinant of a four-by-four matrix over the rationals. -/
def determinant4 (a : Fin 4 → Fin 4 → Rat) : Rat :=
  a 0 0 * det3 (fun i j => a i.succ (triples 3 j)) -
  a 0 1 * det3 (fun i j => a i.succ (triples 2 j)) +
  a 0 2 * det3 (fun i j => a i.succ (triples 1 j)) -
  a 0 3 * det3 (fun i j => a i.succ (triples 0 j))

private theorem char_at_one (a : Matrix 4) :
    determinant4 (fun i j => eye 4 i j - a i j) =
      1 - traceM a + traceM (exteriorSquare a) - traceM (exteriorCube a) + determinant4 a := by
  have p3 : pairs 3 = (1, 2) := rfl
  have p4 : pairs 4 = (1, 3) := rfl
  have p5 : pairs 5 = (2, 3) := rfl
  simp only [matrixTrace, finSum4, finSum6, sum4, exteriorSquare, minor2, exteriorCube,
    determinant4, det3, p3, p4, p5]
  simp [eye, triples, pairs]
  grind only

private theorem generator_mul_entry (c : Crossing 4) (a : Matrix 4) (i j : Fin 4) :
    mul (burauMinusOne [c]) a i j = burauGenerator4 (-1) (-1) c (fun k => a k j) i := by
  change sumOver (List.finRange 4) (fun k =>
    burauGenerator4 (-1) (-1) c (supported k 1) i * a k j) = _
  rw [finSum4]
  obtain ⟨index, sign⟩ := c
  rcases fin_four index with rfl | rfl | rfl | rfl <;>
    rcases fin_four i with rfl | rfl | rfl | rfl <;> cases sign <;>
    simp [burauGenerator4, supported, sum4] <;> grind only

private theorem determinant_generator_mul (c : Crossing 4) (a : Matrix 4) :
    determinant4 (mul (burauMinusOne [c]) a) = determinant4 a := by
  obtain ⟨index, sign⟩ := c
  rcases fin_four index with rfl | rfl | rfl | rfl <;> cases sign <;>
    simp only [determinant4, det3, generator_mul_entry] <;>
    simp [burauGenerator4, triples] <;> grind only

private theorem determinant_burauMinusOne (w : BraidWord 4) :
    determinant4 (burauMinusOne w) = 1 := by
  induction w with
  | nil => decide +kernel
  | cons c w ih =>
    have b : burauMinusOne (c :: w) = mul (burauMinusOne [c]) (burauMinusOne w) :=
      burauWordMatrix_append (-1) (-1) [c] w
    rw [b, determinant_generator_mul, ih]

/-- At parameter minus one, the normalized Laurent trace is the reduced
Burau determinant for every five-strand braid word. -/
theorem determinant4_burauMinusOne_eq_reducedTrace (w : BraidWord 4) :
    determinant4 (fun i j => (if i = j then 1 else 0) - burauMinusOne w i j) =
      SparseLaurent.evaluate (-1) (reducedTracePolynomial w) := by
  change determinant4 (fun i j => eye 4 i j - burauMinusOne w i j) = _
  have traceSquare : traceM (exteriorSquare (burauMinusOne w)) =
      1 + oneThroughLaurentTrace (-1 : Rat) (-1) w := exteriorSquare_burauMinusOne_trace w
  rw [char_at_one, cube_trace, traceSquare, determinant_burauMinusOne]
  have traceB : traceM (burauMinusOne w) = standardBurauTrace4 (-1 : Rat) (-1) w :=
    burauWordMatrix_trace _ _ _
  rw [traceB, evaluate_reducedTracePolynomial (-1) (by decide +kernel)]
  have inverse : ((-1 : Rat)⁻¹) = -1 := by decide +kernel
  rw [inverse]
  grind only

/-- A five-strand unit-Jones knot has reduced Burau determinant at minus
one equal to the sign determined by half its writhe. -/
theorem determinant4_burauMinusOne_of_unitJones (w : BraidWord 4)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    determinant4 (fun i j => (if i = j then 1 else 0) - burauMinusOne w i j) =
      (-1 : Rat)^(-(writhe w/2)) := by
  rw [determinant4_burauMinusOne_eq_reducedTrace,
    SparseLaurent.evaluate_congr (-1) (congrFun (unitJones_reducedTracePolynomial w knot unit))]
  simp [SparseLaurent.evaluate, Rat.add_zero]

end Jones.TL₅
