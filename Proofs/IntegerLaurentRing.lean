import Proofs.SparseLaurentSeparation
import Proofs.SparseLaurentRingEvaluation

/-! Integer Laurent polynomials viewed as functions on nonzero rationals.
Rational interpolation makes the coefficient function independent of the
sparse list used to represent a polynomial. -/

namespace Jones.SparseLaurent

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private def multiply (p : Polynomial) : Polynomial → Polynomial
  | [] => []
  | (e,c)::q => addShift (multiply p q) p e c

private theorem evaluate_multiply (t : Rat) (ht : t ≠ 0) (p q : Polynomial) :
    evaluate t (multiply p q) = evaluate t p * evaluate t q := by
  induction q with
  | nil => exact (Rat.mul_zero _).symm
  | cons term q ih =>
    obtain ⟨e,c⟩ := term
    change evaluate t (addShift (multiply p q) p e c) =
      evaluate t p * ((c : Rat)*t^e+evaluate t q)
    rw [evaluate_addShift _ ht, ih]
    grind only

/-- The nonzero rational parameters used to separate integer Laurent polynomials. -/
abbrev Parameter := { t : Rat // t ≠ 0 }

/-- The ring of functions on the nonzero rationals represented by integer Laurent polynomials. -/
def Laurent := { f : Parameter → Rat // ∃ p : Polynomial, f = fun t => evaluate t.val p }

/-- Regard a sparse list as a Laurent polynomial. -/
def ofPolynomial (p : Polynomial) : Laurent := ⟨fun t => evaluate t.val p, ⟨p,rfl⟩⟩

private theorem ext_value {a b : Laurent} (h : ∀ t, a.val t = b.val t) : a = b :=
  Subtype.ext (funext h)

private def constant (z : Int) : Laurent :=
  ⟨fun _ => (z : Rat), ⟨[(0,z)], by
    funext t
    simp [evaluate, Rat.mul_one, Rat.add_zero]⟩⟩

private def add (a b : Laurent) : Laurent :=
  ⟨fun t => a.val t + b.val t, by
    obtain ⟨p,hp⟩ := a.property
    obtain ⟨q,hq⟩ := b.property
    refine ⟨addShift p q 0 1, ?_⟩
    funext t
    rw [hp,hq,evaluate_addShift _ t.property]
    simp [Rat.one_mul]⟩

private def mul (a b : Laurent) : Laurent :=
  ⟨fun t => a.val t * b.val t, by
    obtain ⟨p,hp⟩ := a.property
    obtain ⟨q,hq⟩ := b.property
    refine ⟨multiply p q, ?_⟩
    funext t
    rw [hp,hq,evaluate_multiply _ t.property]⟩

private def neg (a : Laurent) : Laurent :=
  ⟨fun t => -a.val t, by
    obtain ⟨p,hp⟩ := a.property
    refine ⟨addShift [] p 0 (-1), ?_⟩
    funext t
    rw [hp,evaluate_addShift _ t.property]
    simp [show evaluate t.val [] = 0 from rfl, Rat.intCast_neg, Rat.mul_one, Rat.zero_add,
      Rat.neg_mul, Rat.one_mul]⟩

private def pow (a : Laurent) : Nat → Laurent
  | 0 => constant 1
  | n+1 => mul (pow a n) a

instance : CommRing Laurent where
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  natCast := ⟨fun n => constant n⟩
  ofNat := fun n => ⟨constant n⟩
  intCast := ⟨constant⟩
  nsmul := ⟨fun n a => mul (constant n) a⟩
  zsmul := ⟨fun n a => mul (constant n) a⟩
  npow := ⟨pow⟩
  add_zero a := ext_value fun _ => Rat.add_zero _
  add_comm a b := ext_value fun _ => Rat.add_comm ..
  add_assoc a b c := ext_value fun _ => Rat.add_assoc ..
  mul_assoc a b c := ext_value fun _ => Rat.mul_assoc ..
  mul_one a := ext_value fun _ => Rat.mul_one _
  one_mul a := ext_value fun _ => Rat.one_mul _
  left_distrib a b c := ext_value fun _ => Rat.mul_add ..
  right_distrib a b c := ext_value fun _ => Rat.add_mul ..
  zero_mul a := ext_value fun _ => Rat.zero_mul _
  mul_zero a := ext_value fun _ => Rat.mul_zero _
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := ext_value fun _ => by
    change ((Int.ofNat (n+1) : Int) : Rat) = (Int.ofNat n : Rat)+1
    rw [show (Int.ofNat (n+1) : Int) = Int.ofNat n+1 from rfl, Rat.intCast_add]
    rfl
  neg_add_cancel a := ext_value fun _ => Ring.neg_add_cancel _
  sub_eq_add_neg a b := rfl
  neg_zsmul n a := ext_value fun t => by
    change ((-n : Int) : Rat)*a.val t = -((n : Rat)*a.val t)
    rw [Rat.intCast_neg, Rat.neg_mul]
  intCast_neg n := ext_value fun _ => Rat.intCast_neg _
  mul_comm a b := ext_value fun _ => Rat.mul_comm ..

instance : Inhabited Laurent := ⟨0⟩

theorem intCast_value (c : Int) (t : Parameter) : (Int.cast c : Laurent).val t = (c : Rat) := rfl

theorem mul_value (a b : Laurent) (t : Parameter) : (a*b).val t = a.val t*b.val t := rfl

theorem add_value (a b : Laurent) (t : Parameter) : (a+b).val t = a.val t+b.val t := rfl

/-- Extract the coefficient of a Laurent polynomial, using rational separation
for independence from the chosen representation. -/
noncomputable def laurentCoefficient (p : Laurent) : Int → Int := coefficient p.property.choose

theorem laurentCoefficient_ofPolynomial (p : Polynomial) :
    laurentCoefficient (ofPolynomial p) = coefficient p := by
  apply coefficient_eq_of_evaluations
  intro t ht
  exact (congrFun (ofPolynomial p).property.choose_spec (⟨t,ht⟩ : Parameter)).symm

theorem laurentCoefficient_add (a b : Laurent) (e : Int) :
    laurentCoefficient (a+b) e = laurentCoefficient a e+laurentCoefficient b e := by
  obtain ⟨p,hp⟩ := a.property
  obtain ⟨q,hq⟩ := b.property
  have ap : a = ofPolynomial p := ext_value fun t => congrFun hp t
  have bq : b = ofPolynomial q := ext_value fun t => congrFun hq t
  have sum : a+b = ofPolynomial (addShift p q 0 1) := by
    rw [ap,bq]
    apply ext_value
    intro t
    change evaluate t.val p+evaluate t.val q = evaluate t.val (addShift p q 0 1)
    rw [evaluate_addShift _ t.property]
    simp [Rat.one_mul]
  rw [sum,ap,bq,laurentCoefficient_ofPolynomial,laurentCoefficient_ofPolynomial,
    laurentCoefficient_ofPolynomial,coefficient_addShift]
  simp

theorem laurentCoefficient_int_mul (c : Int) (p : Laurent) (e : Int) :
    laurentCoefficient ((Int.cast c : Laurent)*p) e = c*laurentCoefficient p e := by
  obtain ⟨q,hq⟩ := p.property
  have repr : p = ofPolynomial q := ext_value fun t => congrFun hq t
  rw [repr]
  have scale : (Int.cast c : Laurent)*ofPolynomial q = ofPolynomial (addShift [] q 0 c) := by
    apply ext_value
    intro t
    change (c : Rat)*evaluate t.val q = evaluate t.val (addShift [] q 0 c)
    rw [evaluate_addShift _ t.property]
    simp [show evaluate t.val [] = 0 from rfl, Rat.mul_one, Rat.zero_add]
  rw [scale, laurentCoefficient_ofPolynomial, laurentCoefficient_ofPolynomial, coefficient_addShift]
  simp [coefficient]

/-- A formal Laurent monomial with coefficient one. -/
def monomial (e : Int) : Laurent := ofPolynomial [(e,1)]

@[simp] theorem monomial_value (e : Int) (t : Parameter) : (monomial e).val t = t.val^e := by
  simp [monomial, ofPolynomial, evaluate, Rat.one_mul, Rat.add_zero]

theorem monomial_zero : monomial 0 = 1 := by
  apply ext_value
  intro t
  rw [monomial_value, Rat.zpow_zero]
  rfl

theorem monomial_add (a b : Int) : monomial (a+b) = monomial a*monomial b := by
  apply ext_value
  intro t
  rw [mul_value, monomial_value, monomial_value, monomial_value, Rat.zpow_add t.property]

/-- Evaluating a sparse list at its formal monomial reproduces the same Laurent polynomial. -/
theorem weightedEval_monomial (p : Polynomial) : weightedEval monomial p = ofPolynomial p := by
  induction p with
  | nil => apply ext_value; intro t; rfl
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    rw [weightedEval_cons, ih]
    apply ext_value
    intro t
    rw [add_value,mul_value,intCast_value,monomial_value]
    rfl

end Jones.SparseLaurent
