import Proofs.FourStrandBurauDeterminant
import Proofs.FourStrandTraceCertificate

namespace Jones.TL₄

open Lean.Grind

private theorem rat_mul_zpow (a b : Rat) (n : Int) : (a*b)^n = a^n*b^n := by
  cases n with
  | ofNat k => exact CommSemiring.mul_pow a b k
  | negSucc k =>
    simp only [Int.negSucc_eq, Rat.zpow_neg, ← Int.natCast_succ, Rat.zpow_natCast,
      CommSemiring.mul_pow, Rat.inv_mul_rev]
    exact Rat.mul_comm ..

private theorem rat_one_zpow (n : Int) : (1:Rat)^n = 1 := by
  cases n with
  | ofNat k => exact Semiring.one_pow k
  | negSucc k =>
    simp only [Int.negSucc_eq, Rat.zpow_neg, ← Int.natCast_succ, Rat.zpow_natCast,
      Semiring.one_pow]
    decide +kernel

/-- At the fixed specialization, the trace certificate is a scaled characteristic
value of the standard Burau matrix. This identity holds for every four-braid. -/
theorem burauDeterminant_eq_scaled_traceCertificate (w : BraidWord 3) :
    standardBurauDeterminantOfOneSub 16 (1/16) w =
      -(4369/64 * (-4 : Rat)^writhe w) * traceCertificateValue w := by
  have inv : (16 : Rat)⁻¹ = 1/16 := by decide +kernel
  have characteristic := standardBurauCharacteristicValue_reciprocal
    (16 : Rat) (by decide) (by decide) w 1
  rw [inv] at characteristic
  rw [standardBurauDeterminantOfOneSub, characteristic, traceCertificateValue]
  have first : (-4 : Rat)^writhe w * (4 : Rat)^writhe w = (-16 : Rat)^writhe w := by
    rw [← rat_mul_zpow, show (-4 : Rat)*4 = -16 by decide +kernel]
  have second : (-4 : Rat)^writhe w * (-1/4 : Rat)^writhe w = 1 := by
    rw [← rat_mul_zpow, show (-4 : Rat)*(-1/4) = 1 by decide +kernel, rat_one_zpow]
  have scale : (4369/64 : Rat) * (64/4369) = 1 := by decide +kernel
  grind

/-- At the fixed specialization, the checked four-strand trace window at
`X = 1` computes the same scaled characteristic value. -/
theorem burauDeterminant_eq_scaled_traceWindow (w : BraidWord 3) :
    standardBurauDeterminantOfOneSub 16 (1/16) w =
      -(4369/64 * (-4 : Rat)^writhe w) * traceWindow w 1 := by
  rw [← traceCertificateValue_eq_window, burauDeterminant_eq_scaled_traceCertificate]

/-- For a knot, the scalar is the determinant normalization for four-strand
unknot representatives. -/
theorem burauDeterminant_eq_normalized_traceCertificate (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) :
    standardBurauDeterminantOfOneSub 16 (1/16) w =
      (4369 * (16 : Rat)^((writhe w-3)/2)) * traceCertificateValue w := by
  let k := (writhe w-3)/2
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  rw [length_eq_crossingCounts] at parity
  have counts := writhe_eq_crossingCounts w
  have exponent : writhe w = 3+2*k := by dsimp [k]; omega
  have power : (-4 : Rat)^writhe w = (-64 : Rat)*(16 : Rat)^k := by
    calc
      _ = (-4 : Rat)^(3+2*k) := congrArg (fun n : Int => (-4 : Rat)^n) exponent
      _ = _ := by
        rw [Rat.zpow_add (by decide), ← Jones.GeometricEvaluation.zpow_mul_exp (by decide),
          show (-4 : Rat)^(3:Int) = -64 by decide +kernel,
          show (-4 : Rat)^(2:Int) = 16 by decide +kernel]
  rw [burauDeterminant_eq_scaled_traceCertificate, power]
  change -(4369/64 * (-64 * (16 : Rat)^k)) * traceCertificateValue w =
    4369 * (16 : Rat)^k * traceCertificateValue w
  grind

end Jones.TL₄
