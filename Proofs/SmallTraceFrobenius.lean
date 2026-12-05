import Proofs.MatrixTraceDerivatives

/-! Frobenius trace identities for the two five-strand matrix sizes.
The proofs expand just the fixed-size symbolic traces and use ring arithmetic. -/

namespace Jones.MatrixTraceDerivatives

open Lean.Grind FiniteRingSum

variable {K : Type} [CommRing K]

theorem matrixTrace_square_fin4 (A : SqMatrix (Fin 4) K) (char : (2 : K) = 0) :
    matrixTrace (List.finRange 4) (matrixPositivePower (List.finRange 4) A 1) =
      (matrixTrace (List.finRange 4) A)^2 := by
  have indices : List.finRange 4 = [0, 1, 2, 3] := by decide +kernel
  simp only [indices, matrixPositivePower, matrixTrace, matrixMul, sumOver, List.foldr_cons,
    List.foldr_nil, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  grind only

theorem matrixTrace_cube_fin4 (A : SqMatrix (Fin 4) K) (char : (3 : K) = 0) :
    matrixTrace (List.finRange 4) (matrixPositivePower (List.finRange 4) A 2) =
      (matrixTrace (List.finRange 4) A)^3 := by
  have indices : List.finRange 4 = [0, 1, 2, 3] := by decide +kernel
  simp only [indices, matrixPositivePower, matrixTrace, matrixMul, sumOver, List.foldr_cons,
    List.foldr_nil, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  grind only

theorem matrixTrace_square_fin5 (A : SqMatrix (Fin 5) K) (char : (2 : K) = 0) :
    matrixTrace (List.finRange 5) (matrixPositivePower (List.finRange 5) A 1) =
      (matrixTrace (List.finRange 5) A)^2 := by
  have indices : List.finRange 5 = [0, 1, 2, 3, 4] := by decide +kernel
  simp only [indices, matrixPositivePower, matrixTrace, matrixMul, sumOver, List.foldr_cons,
    List.foldr_nil, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  grind only

theorem matrixTrace_cube_fin5 (A : SqMatrix (Fin 5) K) (char : (3 : K) = 0) :
    matrixTrace (List.finRange 5) (matrixPositivePower (List.finRange 5) A 2) =
      (matrixTrace (List.finRange 5) A)^3 := by
  have indices : List.finRange 5 = [0, 1, 2, 3, 4] := by decide +kernel
  simp only [indices, matrixPositivePower, matrixTrace, matrixMul, sumOver, List.foldr_cons,
    List.foldr_nil, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  grind only

end Jones.MatrixTraceDerivatives
