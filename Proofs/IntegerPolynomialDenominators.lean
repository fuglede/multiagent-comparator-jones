import Init.Data.Rat.Lemmas
import Proofs.IntegerPolynomialHorner

/-!
# Polynomial fractions with powers of a common denominator

Addition and subtraction lift the numerators to the larger denominator
power. Multiplication adds the powers. Only integer coefficients are
used in the computation, and Lean proves that evaluation agrees with
rational arithmetic whenever the base denominator is nonzero.
-/

namespace Jones

open scoped Rat

/-- An integer numerator polynomial over an integral denominator power. -/
structure DenominatorPolynomial (d : Int) where
  numerator : HornerPolynomial
  power : Nat

namespace DenominatorPolynomial

/-- Embed an integer constant. -/
def const (d c : Int) : DenominatorPolynomial d := ⟨HornerPolynomial.const c, 0⟩

/-- Specialize the fraction at an integer. -/
def eval (x : Int) (p : DenominatorPolynomial d) : Rat := p.numerator.eval x /. (d ^ p.power)

private def numeratorAtPower (p : DenominatorPolynomial d) (k : Nat) : HornerPolynomial :=
  p.numerator.scale (d ^ (k - p.power))

instance : Add (DenominatorPolynomial d) := ⟨fun p q =>
  let k := max p.power q.power
  ⟨p.numeratorAtPower k + q.numeratorAtPower k, k⟩⟩

instance : Sub (DenominatorPolynomial d) := ⟨fun p q =>
  let k := max p.power q.power
  ⟨p.numeratorAtPower k - q.numeratorAtPower k, k⟩⟩

instance : Mul (DenominatorPolynomial d) := ⟨fun p q =>
  ⟨p.numerator * q.numerator, p.power + q.power⟩⟩

private theorem eval_numeratorAtPower (x : Int) (p : DenominatorPolynomial d) (k : Nat)
    (h : p.power ≤ k) (hd : d ≠ 0) : (p.numeratorAtPower k).eval x /. (d ^ k) = eval x p := by
  have denom : d ^ k = d ^ (k - p.power) * d ^ p.power := by
    rw [← Int.pow_add]
    congr 1
    omega
  rw [numeratorAtPower, HornerPolynomial.eval_scale, eval, denom]
  exact Rat.divInt_mul_left (Int.pow_ne_zero hd)

private theorem add_same (a b d : Int) (hd : d ≠ 0) : (a + b) /. d = a /. d + b /. d := by
  rw [Rat.divInt_add_divInt a b hd hd, ← Int.add_mul, Rat.divInt_mul_right hd]

private theorem sub_same (a b d : Int) (hd : d ≠ 0) : (a - b) /. d = a /. d - b /. d := by
  rw [Rat.divInt_sub_divInt a b hd hd, ← Int.sub_mul, Rat.divInt_mul_right hd]

/-- Rational specialization preserves integer constants. -/
theorem eval_const (x d c : Int) : eval x (const d c) = (c : Rat) := by
  have invOne : (1 : Rat)⁻¹ = 1 := by decide +kernel
  simp [eval,const,Rat.divInt_eq_div,Rat.div_def,invOne,Rat.mul_one]

/-- Rational specialization preserves addition. -/
theorem eval_add (x : Int) (p q : DenominatorPolynomial d) (hd : d ≠ 0) :
    eval x (p + q) = eval x p + eval x q := by
  let k := max p.power q.power
  change ((p.numeratorAtPower k + q.numeratorAtPower k).eval x /. (d ^ k)) = _
  rw [HornerPolynomial.eval_add, add_same _ _ _ (Int.pow_ne_zero hd),
    eval_numeratorAtPower x p k (Nat.le_max_left ..) hd, eval_numeratorAtPower x q k (Nat.le_max_right ..) hd]

/-- Rational specialization preserves subtraction. -/
theorem eval_sub (x : Int) (p q : DenominatorPolynomial d) (hd : d ≠ 0) :
    eval x (p - q) = eval x p - eval x q := by
  let k := max p.power q.power
  change ((p.numeratorAtPower k - q.numeratorAtPower k).eval x /. (d ^ k)) = _
  rw [HornerPolynomial.eval_sub, sub_same _ _ _ (Int.pow_ne_zero hd),
    eval_numeratorAtPower x p k (Nat.le_max_left ..) hd, eval_numeratorAtPower x q k (Nat.le_max_right ..) hd]

/-- Rational specialization preserves multiplication. -/
theorem eval_mul (x : Int) (p q : DenominatorPolynomial d) :
    eval x (p * q) = eval x p * eval x q := by
  change ((p.numerator * q.numerator).eval x /. (d ^ (p.power + q.power))) = _
  rw [HornerPolynomial.eval_mul, Int.pow_add, eval, eval, Rat.divInt_mul_divInt]

/-- When the denominator is nonzero, a specialized fraction vanishes
exactly when its numerator vanishes. -/
theorem eval_eq_zero_iff (x : Int) (p : DenominatorPolynomial d) (hd : d ≠ 0) :
    eval x p = 0 ↔ p.numerator.eval x = 0 := by
  rw [eval, ← Rat.zero_divInt (d ^ p.power), Rat.divInt_eq_divInt_iff (Int.pow_ne_zero hd) (Int.pow_ne_zero hd)]
  simp [Int.mul_eq_zero, Int.pow_ne_zero (m := p.power) hd]

end DenominatorPolynomial
end Jones
