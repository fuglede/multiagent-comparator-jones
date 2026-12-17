import ArborescentTopology.AlexanderInvariance
import ArborescentTopology.CalculusImports

/-!
# Ordinary derivatives of the normalized symmetric order polynomial
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

def quotient (p q : ℝ[X]) (x : ℝ) := p.eval x / q.eval x
def wronskian (p q : ℝ[X]) := p.derivative*q - p*q.derivative

theorem quotient_derivative (p q : ℝ[X]) (x : ℝ) (j : q.eval x ≠ 0) :
    HasDerivAt (quotient p q) (quotient (wronskian p q) (q^2) x) x := by
  unfold quotient wronskian
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow]
  exact (p.hasDerivAt x).fun_div (q.hasDerivAt x) j

theorem quotient_second (p q : ℝ[X]) (u : p.eval 1 = 1) (v : q.eval 1 = 1)
    (w : p.derivative.eval 1 = q.derivative.eval 1) :
    HasDerivAt (quotient p q) 0 1 ∧
    HasDerivAt (deriv (quotient p q))
      (p.derivative.derivative.eval 1 - q.derivative.derivative.eval 1) 1 := by
  have b : q.eval 1 ≠ 0 := by rw [v];exact one_ne_zero
  have e : (wronskian p q).eval 1 = 0 := by simp [wronskian,u,v,w]
  have z : (q^2).eval 1 = 1 := by rw [eval_pow,v,one_pow]
  constructor
  · have t := quotient_derivative p q 1 b
    simpa only [quotient,e,zero_div] using t
  have t := quotient_derivative (wronskian p q) (q^2) 1 (by rw [z];exact one_ne_zero)
  have m : (wronskian p q).derivative.eval 1 =
      p.derivative.derivative.eval 1 - q.derivative.derivative.eval 1 := by
    simp [wronskian,derivative_mul,u,v]
    ring
  have k : quotient (wronskian (wronskian p q) (q^2)) ((q^2)^2) 1 =
      p.derivative.derivative.eval 1 - q.derivative.derivative.eval 1 := by
    unfold quotient
    rw [wronskian,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,m,e,z,Polynomial.eval_pow,z]
    ring
  rw [k] at t
  apply t.congr_of_eventuallyEq
  filter_upwards [(q.hasDerivAt 1).continuousAt.eventually_ne b] with x a
  exact (quotient_derivative p q x a).deriv

theorem power_second (n : ℕ) :
    ((X:ℝ[X])^n).derivative.derivative.eval 1 = (n:ℝ)*((n:ℝ)-1) := by
  cases n with
  | zero => simp
  | succ n => simp [derivative_X_pow_succ,derivative_X_pow]

theorem Normalized.derivatives {p : ℚ[X]} {u : ℚ} (a : Normalized p u) :
    HasDerivAt (symmetric p) 0 1 ∧ HasDerivAt (deriv (symmetric p)) ((u:ℝ)/12) 1 := by
  obtain ⟨l,r⟩ := a.real_derivatives
  have t := quotient_second (realPoly p) (X^centre p) (by rw [real_one,a.at_one,Rat.cast_one])
    (by simp) (by rw [l];simp [derivative_X_pow])
  have e : quotient (realPoly p) (X^centre p) = symmetric p := by
    funext x
    simp [quotient,symmetric]
  rw [e,power_second] at t
  convert t using 2
  linarith

end Jones.Arborescent.Pillow.Geometry.Alexander
