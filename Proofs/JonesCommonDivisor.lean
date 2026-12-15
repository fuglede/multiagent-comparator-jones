import Proofs.JonesPowerSums

/-!
# Common divisors of signed crossing totals

See notes/jones-common-divisor.md. The checkerboard path representation,
the Laurent divisibility and the determinant interpretation are on paper.
Here we check the polynomial specialization, the deduction of the low
trace identities from the specialized divisor, and the example.
-/

namespace Jones.CommonDivisor
open Lean.Grind Jones.PowerSums
attribute [local instance] Lean.Grind.Semiring.natCast

variable {K : Type} [CommRing K]

/-- The factor appearing at a conjugate Z of X is Laurent, including
at Z = 1. Here W is the inverse of Z, y = Z^d and s = [d]_Z. -/
theorem conjugate (Z W y v s : K) (unit : Z * W = 1) (inv : y * v = 1)
    (series : (1-Z) * s = 1-y) :
    (2-Z-W) * (-Z*v*s^2) = y+v-2 := by
  calc
    _ = v * ((1-Z)*s)^2 := by grind
    _ = _ := by rw [series]; grind

/-- Substitution in a term of the lift with the denominator cleared. -/
theorem specialize (y v u D : K) (inv : y*v = 1)
    (value : D*u = y+v-2) (r k : Nat) :
    D^r * ((y*u)^r * (1-y)^k) = (1-y)^(2*r+k) := by
  have eq : D * (y*u) = (1-y)^2 := by grind
  have twice : ((1-y)^2)^r = (1-y)^(2*r) := by
    induction r with
    | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
    | succ r ih => rw [Semiring.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]
  rw [← Semiring.mul_assoc, ← CommSemiring.mul_pow, eq,
      Semiring.pow_add, twice]

/-- The coefficients of a series multiplied by u^d. -/
def shift (f : Nat → K) (d n : Nat) : K :=
  if n < d then 0 else f (n-d)

/-- Each of the d zero roots in the specialization contributes a shift. -/
theorem oneMore (f : Nat → K) (d n : Nat) :
    shift f (d+1) (n+1) = shift f d n := by
  simp [shift]

private theorem initialConv (f g : Nat → K) (n : Nat)
    (zero : ∀ i, i < n → f i = 0) : conv f g n = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [conv, zero 0 (by omega), Semiring.zero_mul, ih (fun i => f (i+1))
        (fun i h => zero (i+1) (by omega)), Semiring.add_zero]

/-- Take the list of negatives of the eigenvalues of C. If
det(I + u C) - 1 = u^d f, all power sums below d vanish. -/
theorem traceTests (l : List K) (d : Nat) (f : Nat → K)
    (factor : ∀ n : Nat, 0 < n → coeff l n = shift f d n)
    (j : Nat) (pos : 0 < j) (small : j < d) : powers l j = 0 := by
  have van (n : Nat) (p : 0 < n) (h : n < d) : coeff l n = 0 := by
    rw [factor n p, shift, ite_eq_left h]
  cases j with
  | zero => omega
  | succ k =>
    have c := initialConv (fun i => coeff l (i+1)) (powers l) k
                    (fun i h => van (i+1) (by omega) (by omega))
    have h := newton l (k+1)
    rw [conv, c, van _ pos small, coeff, Semiring.one_mul, Semiring.mul_zero,
      Semiring.add_zero, Semiring.add_zero] at h
    exact h

theorem signCount (d h k : Nat) (obstruction : d ≤ 2*h+2)
    (index : h ≤ k) : (d-1)/2 ≤ k := by omega

/-- The path family has determinant one, with nonzero first trace. -/
theorem path (d : Int) (hd : 2 ≤ d) :
    1 * (1 - d^2 * (-d^2)) - d^2 * d^2 = 1 ∧ 0 + (-d^2) ≠ 0 := by
  have nz : d ≠ 0 := by omega
  constructor
  · grind
  · simp [Int.pow_succ, Int.mul_eq_zero, nz]

end Jones.CommonDivisor
