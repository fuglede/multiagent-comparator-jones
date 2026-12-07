import Proofs.SparseLaurent

/-!
# Laurent coefficient convolution

A finite list of monomial terms may contain repeated degrees. Convolution
depends only on the coefficient functions of its two arguments.
-/

namespace Jones.SparseLaurent

def convolution (p q : Polynomial) (e : Int) : Int :=
  (p.map fun (d, a) => a * coefficient q (e-d)).sum

@[simp] theorem convolution_nil_left (q : Polynomial) (e : Int) : convolution [] q e = 0 := rfl

theorem convolution_cons_left (d a : Int) (p q : Polynomial) (e : Int) :
    convolution ((d,a) :: p) q e = a * coefficient q (e-d) + convolution p q e := rfl

theorem convolution_cons_right (d a : Int) (p q : Polynomial) (e : Int) :
    convolution p ((d,a) :: q) e = a * coefficient p (e-d) + convolution p q e := by
  induction p with
  | nil => simp [convolution, coefficient]
  | cons x p ih =>
    obtain ⟨f,b⟩ := x
    rw [convolution_cons_left, convolution_cons_left, ih]
    change b * ((if e-f = d then a else 0) + coefficient q (e-f)) +
      (a * coefficient p (e-d) + convolution p q e) =
      a * ((if e-d = f then b else 0) + coefficient p (e-d)) +
        (b * coefficient q (e-f) + convolution p q e)
    have iff : e-d = f ↔ e-f = d := by omega
    simp only [iff, Int.mul_add]
    by_cases h : e-f = d
    · simp only [h, ite_true, Int.mul_comm b a]
      omega
    · simp only [h, ite_false, Int.mul_zero]
      omega

theorem convolution_comm (p q : Polynomial) (e : Int) : convolution p q e = convolution q p e := by
  induction p with
  | nil =>
    simp only [convolution_nil_left]
    induction q with
    | nil => rfl
    | cons x q ih =>
      obtain ⟨d,a⟩ := x
      rw [convolution_cons_left, ← ih]
      simp [coefficient]
  | cons x p ih =>
    obtain ⟨d,a⟩ := x
    rw [convolution_cons_left, convolution_cons_right, ih]

theorem convolution_congr {p p' q q' : Polynomial} (hp : coefficient p = coefficient p')
    (hq : coefficient q = coefficient q') (e : Int) : convolution p q e = convolution p' q' e := by
  have right {s t : Polynomial} (h : coefficient s = coefficient t) (u : Polynomial) :
      convolution u s e = convolution u t e := by
    unfold convolution
    rw [h]
  exact (right hq p).trans ((convolution_comm p q' e).trans
    ((right hp q').trans (convolution_comm q' p' e)))

theorem convolution_append_left (p q r : Polynomial) (e : Int) :
    convolution (p ++ q) r e = convolution p r e + convolution q r e := by
  simp only [convolution, List.map_append, List.sum_append]

theorem convolution_append_right (p q r : Polynomial) (e : Int) :
    convolution p (q ++ r) e = convolution p q e + convolution p r e := by
  rw [convolution_comm p (q ++ r), convolution_append_left, convolution_comm q p, convolution_comm r p]

theorem coefficient_append (p q : Polynomial) (e : Int) :
    coefficient (p ++ q) e = coefficient p e + coefficient q e := by
  simp only [coefficient, List.map_append, List.sum_append]

/-- Shift and scale every monomial without combining equal degrees. -/
def shiftTerms (p : Polynomial) (shift scale : Int) : Polynomial :=
  p.map fun (d,a) => (d+shift, scale*a)

theorem coefficient_shiftTerms (p : Polynomial) (shift scale e : Int) :
    coefficient (shiftTerms p shift scale) e = scale * coefficient p (e-shift) := by
  induction p with
  | nil => simp [shiftTerms, coefficient]
  | cons x p ih =>
    obtain ⟨d,a⟩ := x
    change (if e = d+shift then scale*a else 0) + coefficient (shiftTerms p shift scale) e =
      scale * ((if e-shift = d then a else 0) + coefficient p (e-shift))
    simp only [ih, Int.mul_add, show e-shift = d ↔ e = d+shift by omega]
    by_cases h : e = d+shift <;> simp [h]

theorem convolution_shift_left (p q : Polynomial) (shift scale e : Int) :
    convolution (shiftTerms p shift scale) q e = scale * convolution p q (e-shift) := by
  induction p with
  | nil => simp [shiftTerms]
  | cons x p ih =>
    obtain ⟨d,a⟩ := x
    change (scale*a) * coefficient q (e - (d+shift)) + convolution (shiftTerms p shift scale) q e =
      scale * (a * coefficient q (e-shift-d) + convolution p q (e-shift))
    rw [ih, Int.mul_add, Int.mul_assoc, show e - (d+shift) = e-shift-d by omega]

theorem convolution_shift_right (p q : Polynomial) (shift scale e : Int) :
    convolution p (shiftTerms q shift scale) e = scale * convolution p q (e-shift) := by
  rw [convolution_comm p _, convolution_shift_left, convolution_comm q p]

theorem convolution_addShift_right (p left right : Polynomial) (shift scale e : Int) :
    convolution p (addShift left right shift scale) e =
      convolution p left e + scale * convolution p right (e-shift) := by
  have equivalent : coefficient (addShift left right shift scale) =
      coefficient (left ++ shiftTerms right shift scale) := by
    funext j
    rw [coefficient_addShift, coefficient_append, coefficient_shiftTerms]
  rw [convolution_congr rfl equivalent, convolution_append_right, convolution_shift_right]

/-- Multiply two term lists by distributing every monomial without
combining equal degrees. -/
def multiplyTerms (p q : Polynomial) : Polynomial :=
  p.flatMap fun (d,a) => shiftTerms q d a

theorem coefficient_multiplyTerms (p q : Polynomial) (e : Int) :
    coefficient (multiplyTerms p q) e = convolution p q e := by
  induction p with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨d,a⟩ := x
    simp only [multiplyTerms, List.flatMap_cons, coefficient_append, coefficient_shiftTerms,
      convolution_cons_left] at ih ⊢
    rw [ih]

theorem convolution_multiplyTerms_left (p q r : Polynomial) (e : Int) :
    convolution (multiplyTerms p q) r e = convolution p (multiplyTerms q r) e := by
  induction p with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨d,a⟩ := x
    simp only [multiplyTerms, List.flatMap_cons, convolution_append_left, convolution_cons_left,
      convolution_shift_left] at ih ⊢
    rw [ih]
    exact congrArg (fun z => a*z + convolution tail (multiplyTerms q r) e)
      (coefficient_multiplyTerms q r (e-d)).symm

private theorem convolution_timesLoop (p q : Polynomial) (e : Int) :
    convolution p (timesLoop q) e = -convolution p q (e-2) - convolution p q (e+2) := by
  induction p with
  | nil => simp
  | cons x p ih =>
    obtain ⟨d,a⟩ := x
    rw [convolution_cons_left, convolution_cons_left, convolution_cons_left, coefficient_timesLoop, ih,
      show e-d-2 = e-2-d by omega, show e-d+2 = e+2-d by omega, Int.mul_sub, Int.mul_neg]
    omega

/-- Multiplication of powers of the loop factor adds their exponents. -/
theorem convolution_loopPolynomial (m k : Nat) (e : Int) :
    convolution (loopPolynomial m) (loopPolynomial k) e = loopPowerCoefficient (m+k) e := by
  induction k generalizing e with
  | zero =>
    change convolution (loopPolynomial m) [(0,1)] e = loopPowerCoefficient (m+0) e
    rw [convolution_cons_right, convolution_comm (loopPolynomial m) [], convolution_nil_left,
      Int.sub_zero, Int.one_mul, Int.add_zero, coefficient_loopPolynomial, Nat.add_zero]
  | succ k ih =>
    change convolution (loopPolynomial m) (timesLoop (loopPolynomial k)) e = loopPowerCoefficient (m+k+1) e
    rw [convolution_timesLoop, ih, ih]
    rfl

end Jones.SparseLaurent
