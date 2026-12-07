import Init.Grind

/-! Truncated polynomials modulo `x^5`. -/

namespace Jones

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

structure TaylorFour (K : Type) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K
  c4 : K
  deriving Inhabited, DecidableEq

namespace TaylorFour

variable {K : Type} [CommRing K]

omit [CommRing K] in
@[ext] theorem ext {a b : TaylorFour K} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; congr

private def add (a b : TaylorFour K) : TaylorFour K :=
  ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4⟩

private def mul (a b : TaylorFour K) : TaylorFour K :=
  ⟨a.c0*b.c0,
    a.c0*b.c1+a.c1*b.c0,
    a.c0*b.c2+a.c1*b.c1+a.c2*b.c0,
    a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0,
    a.c0*b.c4+a.c1*b.c3+a.c2*b.c2+a.c3*b.c1+a.c4*b.c0⟩

private def neg (a : TaylorFour K) : TaylorFour K := ⟨-a.c0,-a.c1,-a.c2,-a.c3,-a.c4⟩
private def sub (a b : TaylorFour K) : TaylorFour K :=
  ⟨a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3, a.c4-b.c4⟩
private def const (c : K) : TaylorFour K := ⟨c,0,0,0,0⟩
private def scale (c : K) (a : TaylorFour K) : TaylorFour K := ⟨c*a.c0,c*a.c1,c*a.c2,c*a.c3,c*a.c4⟩
private def power (a : TaylorFour K) : Nat → TaylorFour K
  | 0 => const 1
  | n+1 => mul (power a n) a

instance : CommRing (TaylorFour K) where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨fun n => const (n : K)⟩
  ofNat := fun n => ⟨const (OfNat.ofNat (α := K) n)⟩
  intCast := ⟨fun n => const (Int.cast n)⟩
  nsmul := ⟨fun n a => scale (n : K) a⟩
  zsmul := ⟨fun n a => scale (Int.cast n) a⟩
  npow := ⟨power⟩
  add_zero a := by
    change add a (const 0) = a
    apply ext <;> dsimp only [add, const] <;> (grind)
  add_comm a b := by
    change add a b = add b a
    apply ext <;> dsimp only [add] <;> (grind)
  add_assoc a b c := by
    change add (add a b) c = add a (add b c)
    apply ext <;> dsimp only [add] <;> (grind)
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    apply ext <;> dsimp only [mul] <;> (grind)
  mul_one a := by
    change mul a (const 1) = a
    apply ext <;> dsimp only [mul, const] <;> (grind)
  one_mul a := by
    change mul (const 1) a = a
    apply ext <;> dsimp only [mul, const] <;> (grind)
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c)
    apply ext <;> dsimp only [mul, add] <;> (grind)
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    apply ext <;> dsimp only [mul, add] <;> (grind)
  zero_mul a := by
    change mul (const 0) a = const 0
    apply ext <;> dsimp only [mul, const] <;> (grind)
  mul_zero a := by
    change mul a (const 0) = const 0
    apply ext <;> dsimp only [mul, const] <;> (grind)
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := by
    change const (OfNat.ofNat (α := K) (n+1)) = add (const (OfNat.ofNat (α := K) n)) (const 1)
    apply ext <;> dsimp only [const, add] <;> (first | exact Semiring.ofNat_succ n | grind)
  ofNat_eq_natCast n := by
    change const (OfNat.ofNat (α := K) n) = const (n : K)
    apply ext <;> dsimp only [const] <;> (first | exact Semiring.ofNat_eq_natCast n | rfl)
  nsmul_eq_natCast_mul n a := by
    change scale (n : K) a = mul (const (n : K)) a
    apply ext <;> dsimp only [scale, mul, const] <;> (grind)
  neg_add_cancel a := by
    change add (neg a) a = const 0
    apply ext <;> dsimp only [neg, add, const] <;> (grind)
  sub_eq_add_neg a b := by
    change sub a b = add a (neg b)
    apply ext <;> dsimp only [sub, add, neg] <;> (grind)
  neg_zsmul n a := by
    change scale (Int.cast (-n)) a = neg (scale (Int.cast n) a)
    apply ext <;> dsimp only [scale, neg] <;> (rw [Ring.intCast_neg] <;> grind)
  zsmul_natCast_eq_nsmul n a := by
    change scale (Int.cast (n : Int)) a = scale (n : K) a
    apply ext <;> dsimp only [scale] <;> (rw [Ring.intCast_natCast])
  intCast_ofNat n := by
    change const (Int.cast (Int.ofNat n) : K) = const (OfNat.ofNat (α := K) n)
    apply ext <;> dsimp only [const] <;> (first | exact Ring.intCast_ofNat n | rfl)
  intCast_neg n := by
    change const (Int.cast (-n) : K) = neg (const (Int.cast n))
    apply ext <;> dsimp only [const, neg] <;> (first | exact Ring.intCast_neg n | grind)
  mul_comm a b := by
    change mul a b = mul b a
    apply ext <;> dsimp only [mul] <;> (grind)

def parameter : TaylorFour K := ⟨1,1,0,0,0⟩
def reciprocal : TaylorFour K := ⟨1,-1,1,-1,1⟩

theorem parameter_mul_reciprocal : (parameter : TaylorFour K)*reciprocal = 1 := by
  change mul (parameter : TaylorFour K) reciprocal = const 1
  apply ext <;> dsimp only [mul,parameter,reciprocal,const] <;> grind

theorem coeff_zero_add (a b : TaylorFour K) : (a+b).c0 = a.c0+b.c0 := rfl

theorem coeff_zero_mul (a b : TaylorFour K) : (a*b).c0 = a.c0*b.c0 := rfl

theorem coeff_zero_sub (a b : TaylorFour K) : (a-b).c0 = a.c0-b.c0 := rfl

theorem square_c3_char_two (a : TaylorFour K) (two : (2 : K) = 0) : (a^2).c3 = 0 := by
  rw [Semiring.pow_succ, Semiring.pow_one]
  change (mul a a).c3 = 0
  dsimp only [mul]
  grind

/-- Cubing in characteristic three dilates exponents by three. -/
theorem cube_coefficients_char_three (a : TaylorFour K) (three : (3 : K) = 0) :
    a^3 = ⟨a.c0^3,0,0,a.c1^3,0⟩ := by
  rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_one]
  change mul (mul a a) a = _
  apply ext <;> dsimp only [mul] <;> grind only

theorem cube_c4_char_three (a : TaylorFour K) (three : (3 : K) = 0) : (a^3).c4 = 0 := by
  rw [cube_coefficients_char_three a three]

theorem normalized_square_c3 (b c : TaylorFour K) (char : (2 : K) = 0)
    (b0 : b.c0 = -1) :
    let s := (parameter : TaylorFour K)+reciprocal
    (s*s-1+s*b^2+c^2).c3 = 1 := by
  dsimp only
  rw [Semiring.pow_succ b 1, Semiring.pow_one, Semiring.pow_succ c 1, Semiring.pow_one]
  let s := add (parameter : TaylorFour K) reciprocal
  change (add (add (sub (mul s s) (const 1)) (mul s (mul b b))) (mul c c)).c3 = 1
  dsimp only [s, parameter, reciprocal, add, sub, mul, const]
  grind only

theorem normalized_cube_c4 (b c : TaylorFour K) (char : (3 : K) = 0)
    (b0 : b.c0 = -1) :
    let s := (parameter : TaylorFour K)+reciprocal
    (s*s-1+s*b^3+c^3).c4 = 1 := by
  dsimp only
  rw [Semiring.pow_succ b 2, Semiring.pow_succ b 1, Semiring.pow_one,
    Semiring.pow_succ c 2, Semiring.pow_succ c 1, Semiring.pow_one]
  let s := add (parameter : TaylorFour K) reciprocal
  change (add (add (sub (mul s s) (const 1)) (mul s (mul (mul b b) b))) (mul (mul c c) c)).c4 = 1
  dsimp only [s, parameter, reciprocal, add, sub, mul, const]
  grind only

end TaylorFour

end Jones
