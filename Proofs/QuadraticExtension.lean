import Init.Grind

/-! A quadratic extension with a prescribed quadratic relation for its generator. -/

namespace Jones

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

structure Quadratic {K : Type} [Zero K] (square : K) (linear : K := 0) where
  real : K
  imag : K
  deriving DecidableEq

namespace Quadratic

variable {K : Type} [CommRing K] {square linear : K}

private theorem ext {x y : Quadratic square linear} (real : x.real = y.real) (imag : x.imag = y.imag) :
    x = y := by
  cases x
  cases y
  cases real
  cases imag
  rfl

private def natural (n : Nat) : Quadratic square linear := ⟨Nat.cast n, 0⟩
private def integer (n : Int) : Quadratic square linear := ⟨Int.cast n, 0⟩

private def add (x y : Quadratic square linear) : Quadratic square linear :=
  ⟨x.real + y.real, x.imag + y.imag⟩

private def mul (x y : Quadratic square linear) : Quadratic square linear :=
  ⟨x.real*y.real + square*x.imag*y.imag, x.real*y.imag + x.imag*y.real + linear*x.imag*y.imag⟩

private def neg (x : Quadratic square linear) : Quadratic square linear := ⟨-x.real,-x.imag⟩

private def pow (x : Quadratic square linear) : Nat → Quadratic square linear
  | 0 => natural 1
  | n+1 => mul (pow x n) x

private theorem integer_ofNat (n : Nat) : (integer (Int.ofNat n) : Quadratic square linear) = natural n := by
  apply ext
  · change (Int.cast (OfNat.ofNat n : Int) : K) = Nat.cast n
    rw [Ring.intCast_ofNat, Semiring.ofNat_eq_natCast]
  · rfl

instance : CommRing (Quadratic square linear) where
  add := add
  mul := mul
  neg := neg
  sub x y := add x (neg y)
  natCast := ⟨natural⟩
  ofNat n := ⟨natural n⟩
  intCast := ⟨integer⟩
  nsmul := ⟨fun n x => mul (natural n) x⟩
  zsmul := ⟨fun n x => mul (integer n) x⟩
  npow := ⟨pow⟩
  add_zero x := by
    change add x (natural 0) = x
    apply ext <;> simp only [add, natural] <;> grind only
  add_comm x y := by
    change add x y = add y x
    apply ext <;> simp only [add] <;> grind only
  add_assoc x y z := by
    change add (add x y) z = add x (add y z)
    apply ext <;> simp only [add] <;> grind only
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    apply ext <;> simp only [mul] <;> grind only
  mul_one x := by
    change mul x (natural 1) = x
    apply ext <;> simp only [mul, natural] <;> grind only
  one_mul x := by
    change mul (natural 1) x = x
    apply ext <;> simp only [mul, natural] <;> grind only
  left_distrib x y z := by
    change mul x (add y z) = add (mul x y) (mul x z)
    apply ext <;> simp only [mul, add] <;> grind only
  right_distrib x y z := by
    change mul (add x y) z = add (mul x z) (mul y z)
    apply ext <;> simp only [mul, add] <;> grind only
  zero_mul x := by
    change mul (natural 0) x = natural 0
    apply ext <;> simp only [mul, natural] <;> grind only
  mul_zero x := by
    change mul x (natural 0) = natural 0
    apply ext <;> simp only [mul, natural] <;> grind only
  mul_comm x y := by
    change mul x y = mul y x
    apply ext <;> simp only [mul] <;> grind only
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply ext
    · change (Nat.cast (n+1) : K) = Nat.cast n + Nat.cast 1
      simp only [← Semiring.ofNat_eq_natCast]
      exact Semiring.ofNat_succ n
    · change (0 : K) = 0+0
      exact (Semiring.add_zero _).symm
  neg_add_cancel x := by
    change add (neg x) x = natural 0
    apply ext <;> simp only [add, neg, natural] <;> grind only
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n x := by
    change mul (integer (-n)) x = neg (mul (integer n) x)
    apply ext <;> simp only [mul, neg, integer, Ring.intCast_neg] <;> grind only
  zsmul_natCast_eq_nsmul n x := by
    change mul (integer (Int.ofNat n)) x = mul (natural n) x
    rw [integer_ofNat]
  intCast_ofNat := integer_ofNat
  intCast_neg n := by
    change integer (-n) = neg (integer n)
    apply ext <;> simp only [integer, neg, Ring.intCast_neg] <;> grind only

def generator : Quadratic square linear := ⟨0,1⟩

theorem generator_square : (generator : Quadratic square linear) * generator = ⟨square,linear⟩ := by
  change mul generator generator = _
  apply ext <;> simp only [generator, mul] <;> grind only

theorem real_intCast (n : Int) : (Int.cast n : Quadratic square linear).real = Int.cast n := rfl

theorem real_add (x y : Quadratic square linear) : (x+y).real = x.real+y.real := rfl

theorem real_mul_intCast (x : Quadratic square linear) (n : Int) :
    (x * Int.cast n).real = x.real * Int.cast n := by
  change (mul x (integer n)).real = _
  simp only [mul, integer, Semiring.mul_zero, Semiring.add_zero]

end Quadratic

end Jones
