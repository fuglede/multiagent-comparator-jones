import ArborescentTopology.SumPolynomial

/-!
# The centred second derivative of a reciprocal polynomial at one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

def first (p : ℚ[X]) := p.derivative.eval 1
def second (p : ℚ[X]) := p.derivative.derivative.eval 1
def degreeQ (p : ℚ[X]) : ℚ := p.natDegree

/-- j is twelve times the logarithmic second derivative in the
coordinate X = exp(h), so the jet is additive under multiplication. -/
structure Centred (p : ℚ[X]) (j : ℚ) : Prop where
  value : p.eval 1 ≠ 0
  reciprocal : p.reverse = p
  linear : 2 * first p = p.eval 1 * degreeQ p
  quadratic : 12 * second p = p.eval 1 * (3 * degreeQ p * (degreeQ p - 2) + j)

variable {p q : ℚ[X]} {u v : ℚ}

theorem first_mul (p q : ℚ[X]) :
    first (p*q) = first p * q.eval 1 + p.eval 1 * first q := by
  simp [first,derivative_mul]

theorem second_mul (p q : ℚ[X]) :
    second (p*q) = second p * q.eval 1 + 2 * first p * first q + p.eval 1 * second q := by
  simp only [first,second,derivative_mul,map_add,eval_add,eval_mul]
  ring

theorem degree_mul (a : p ≠ 0) (b : q ≠ 0) :
    degreeQ (p*q) = degreeQ p + degreeQ q := by
  simp [degreeQ,natDegree_mul a b]

namespace Centred

theorem ne (a : Centred p u) : p ≠ 0 := fun e => a.value (by rw [e,eval_zero])

theorem one : Centred 1 0 := by
  constructor <;> simp [first,second,degreeQ,Polynomial.reverse,Polynomial.reflect_one]

theorem mul (a : Centred p u) (b : Centred q v) : Centred (p*q) (u+v) := by
  constructor
  · rw [eval_mul];exact mul_ne_zero a.value b.value
  · rw [reverse_mul_of_domain,a.reciprocal,b.reciprocal]
  · rw [degree_mul a.ne b.ne,first_mul,eval_mul]
    linear_combination q.eval 1 * a.linear + p.eval 1 * b.linear
  rw [degree_mul a.ne b.ne,second_mul,eval_mul]
  linear_combination q.eval 1 * a.quadratic + p.eval 1 * b.quadratic +
    12*first q * a.linear + 6*p.eval 1*degreeQ p * b.linear

theorem cancel (a : Centred p u) (t : Centred (p*q) (u+v)) : Centred q v := by
  have b : q.eval 1 ≠ 0 := fun e => t.value (by rw [eval_mul,e,mul_zero])
  have j := degree_mul a.ne (show q ≠ 0 from fun e => b (by rw [e,eval_zero]))
  have l : 2 * first q = q.eval 1 * degreeQ q := by
    apply mul_left_cancel₀ a.value
    have d := t.linear
    rw [j,first_mul,eval_mul] at d
    linear_combination d - q.eval 1*a.linear
  refine ⟨b,?_,l,?_⟩
  · have e := t.reciprocal
    rwa [reverse_mul_of_domain,a.reciprocal,mul_right_inj' a.ne] at e
  apply mul_left_cancel₀ a.value
  have d := t.quadratic
  rw [j,second_mul,eval_mul] at d
  linear_combination d - q.eval 1 * a.quadratic - 12*first q * a.linear -
    6*p.eval 1*degreeQ p * l

end Centred

end Jones.Arborescent.Pillow.Geometry.Alexander
