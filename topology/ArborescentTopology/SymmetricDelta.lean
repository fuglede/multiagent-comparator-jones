import ArborescentTopology.AlexanderJet

/-!
# The symmetric Alexander polynomial normalized at one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

def centre (p : ℚ[X]) := p.natDegree / 2

def realPoly (p : ℚ[X]) := p.map (algebraMap ℚ ℝ)

def symmetric (p : ℚ[X]) (t : ℝ) := (realPoly p).eval t / t ^ centre p

theorem real_one (p : ℚ[X]) : (realPoly p).eval 1 = ((p.eval 1 : ℚ) : ℝ) := by
  rw [realPoly,eval_map]
  simp

variable {p : ℚ[X]} {u : ℚ}

theorem Normalized.degree (a : Normalized p u) : p.natDegree = centre p + centre p := by
  obtain ⟨m,e⟩ := a.even
  unfold centre
  omega

theorem Normalized.symmetric_one (a : Normalized p u) : symmetric p 1 = 1 := by
  rw [symmetric,real_one,a.at_one,one_pow,div_one,Rat.cast_one]

theorem Normalized.symmetric_inv (a : Normalized p u) (x : ℝ) (e : x ≠ 0) :
    symmetric p x⁻¹ = symmetric p x := by
  let _ := invertibleOfNonzero e
  have t := eval₂_reverse_mul_pow (algebraMap ℚ ℝ) x p
  rw [a.reciprocal,invOf_eq_inv,a.degree,pow_add] at t
  rw [symmetric,symmetric,realPoly,eval_map,eval_map,← t,inv_pow,div_inv_eq_mul,← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero _ e)]

theorem Normalized.real_derivatives (a : Normalized p u) :
    (realPoly p).derivative.eval 1 = (centre p : ℝ) ∧
    12 * (realPoly p).derivative.derivative.eval 1 =
      12 * (centre p:ℝ) * ((centre p:ℝ) - 1) + u := by
  have d : degreeQ p = 2 * (centre p : ℚ) := by
    rw [degreeQ,a.degree,Nat.cast_add,two_mul]
  have k := a.linear
  have b := a.quadratic
  rw [a.at_one,d] at k b
  have l : first p = (centre p:ℚ) := by linarith
  have r : 12 * second p = 12 * (centre p:ℚ) * ((centre p:ℚ) - 1) + u := by linarith
  have v := congrArg (fun z : ℚ => (z:ℝ)) r
  constructor
  · rw [realPoly,derivative_map,← realPoly,real_one,← first,l,Rat.cast_natCast]
  rw [realPoly,derivative_map,derivative_map,← realPoly,real_one,← second]
  simpa using v

open Jones.Arborescent.Boundary (det)

def delta (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) (m : V) :=
  symmetric (polynomial d a z m)

theorem normalized_delta (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) (m : V)
    (e : det m d.raw.vec = 1) :
    delta d a z m 1 = 1 ∧ ∀ x : ℝ, x ≠ 0 → delta d a z m x⁻¹ = delta d a z m x := by
  have u := jet d a z m e
  exact ⟨u.symmetric_one,u.symmetric_inv⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
