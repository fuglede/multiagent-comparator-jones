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

theorem ext_value {a b : Laurent} (h : ∀ t, a.val t = b.val t) : a = b :=
  Subtype.ext (funext h)

/-- Equal evaluations on the positive rationals imply equality in the
integer Laurent ring. -/
theorem ext_value_of_positive {a b : Laurent}
    (h : ∀ t : Parameter, 0 < t.val → a.val t = b.val t) : a = b := by
  obtain ⟨p,hp⟩ := a.property
  obtain ⟨q,hq⟩ := b.property
  have coefficients := coefficient_eq_of_positive_evaluations p q (fun t positive => by
    have evaluated := h ⟨t,Rat.ne_of_gt positive⟩ positive
    rw [hp,hq] at evaluated
    exact evaluated)
  apply ext_value
  intro t
  rw [hp,hq]
  exact evaluate_congr _ (congrFun coefficients)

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

theorem neg_value (a : Laurent) (t : Parameter) : (-a).val t = -a.val t := rfl

theorem sub_value (a b : Laurent) (t : Parameter) : (a-b).val t = a.val t-b.val t := by
  rw [Ring.sub_eq_add_neg,add_value,neg_value,Rat.sub_eq_add_neg]


theorem pow_value (a : Laurent) (n : Nat) (t : Parameter) : (a^n).val t = a.val t^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Rat.pow_zero]; rfl
  | succ n ih => rw [Semiring.pow_succ,mul_value,ih,Rat.pow_succ]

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

/-- The nonzero coefficients have degree at most `bound`. -/
def DegreeLE (p : Laurent) (bound : Int) : Prop :=
  ∀ e : Int, bound < e → laurentCoefficient p e = 0

theorem degreeLE_ofPolynomial {p : Polynomial} {h : Int}
    (hp : ∀ term ∈ p, term.1 ≤ h) : DegreeLE (ofPolynomial p) h := by
  intro e he
  rw [laurentCoefficient_ofPolynomial]
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    have bound := hp (d,c) (by simp)
    change (if e = d then c else 0)+coefficient p e = 0
    simp [show e ≠ d by omega, ih (fun x mem => hp x (List.mem_cons_of_mem _ mem))]

private theorem coefficient_eq_zero_of_absent (p : Polynomial) (e : Int)
    (absent : e ∉ p.map Prod.fst) : coefficient p e = 0 := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    simp only [List.map_cons, List.mem_cons, _root_.not_or] at absent
    change (if e = d then c else 0)+coefficient p e = 0
    simp [absent.1, ih absent.2]

private theorem coefficient_filter_le (p : Polynomial) (bound e : Int) :
    coefficient (p.filter fun term => decide (term.1 ≤ bound)) e =
      if e ≤ bound then coefficient p e else 0 := by
  induction p with
  | nil => simp [coefficient]
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    by_cases h : d ≤ bound
    · rw [List.filter_cons, ite_eq_left (decide_eq_true h)]
      change (if e = d then c else 0)+coefficient (p.filter fun term => decide (term.1 ≤ bound)) e =
        if e ≤ bound then (if e = d then c else 0)+coefficient p e else 0
      rw [ih]
      by_cases he : e ≤ bound
      · simp [he]
      · simp [he, show e ≠ d by omega]
    · rw [List.filter_cons, ite_eq_right (by simpa using h), ih]
      change (if e ≤ bound then coefficient p e else 0) =
        if e ≤ bound then (if e = d then c else 0)+coefficient p e else 0
      by_cases he : e ≤ bound
      · simp [he, show e ≠ d by omega]
      · simp [he]

private theorem exists_bounded_repr {p : Laurent} {bound : Int} (h : DegreeLE p bound) :
    ∃ list : Polynomial, p = ofPolynomial list ∧ ∀ term ∈ list, term.1 ≤ bound := by
  obtain ⟨original,eq⟩ := p.property
  have repr : p = ofPolynomial original := ext_value fun t => congrFun eq t
  let bounded := original.filter fun term => decide (term.1 ≤ bound)
  have bounding (term : Int × Int) (mem : term ∈ bounded) : term.1 ≤ bound :=
    of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨bounded, ?_, bounding⟩
  rw [repr]
  apply ext_value
  intro t
  apply evaluate_congr
  intro e
  change coefficient original e = coefficient bounded e
  rw [show bounded = original.filter (fun term => decide (term.1 ≤ bound)) by rfl,
    coefficient_filter_le]
  by_cases inside : e ≤ bound
  · simp [inside]
  · have zero := h e (by omega)
    rw [repr,laurentCoefficient_ofPolynomial] at zero
    simp [inside,zero]

private theorem coefficient_multiply_at_or_above {p q : Polynomial} {a b e : Int}
    (hp : ∀ term ∈ p, term.1 ≤ a) (hq : ∀ term ∈ q, term.1 ≤ b) (he : a+b ≤ e) :
    coefficient (multiply p q) e =
      if e = a+b then coefficient p a*coefficient q b else 0 := by
  induction q with
  | nil => simp [coefficient,multiply]
  | cons term q ih =>
    obtain ⟨d,c⟩ := term
    have bound : d ≤ b := hq (d,c) (by simp)
    change coefficient (addShift (multiply p q) p d c) e = _
    rw [coefficient_addShift, ih (fun x mem => hq x (List.mem_cons_of_mem _ mem))]
    change (if e = a+b then coefficient p a*coefficient q b else 0)+c*coefficient p (e-d) =
      if e = a+b then coefficient p a*((if b = d then c else 0)+coefficient q b) else 0
    by_cases same : e = a+b ∧ d = b
    · obtain ⟨eqE,eqD⟩ := same
      subst e
      subst d
      rw [show a+b-b = a by omega]
      simp only [↓reduceIte]
      grind only
    · have zero := coefficient_eq_zero_of_absent p (e-d) (by
        intro mem
        obtain ⟨term,hm,key⟩ := List.mem_map.mp mem
        have upper := hp term hm
        omega)
      rw [zero,Int.mul_zero,Int.add_zero]
      by_cases eq : e = a+b
      · simp [eq,show b ≠ d by omega]
      · simp [eq]

/-- At or above the sum of two upper degree bounds, multiplication can
contribute only the product of the two boundary coefficients. -/
theorem laurentCoefficient_mul_at_or_above {p q : Laurent} {a b e : Int}
    (hp : DegreeLE p a) (hq : DegreeLE q b) (he : a+b ≤ e) :
    laurentCoefficient (p*q) e =
      if e = a+b then laurentCoefficient p a*laurentCoefficient q b else 0 := by
  obtain ⟨u,rfl,hu⟩ := exists_bounded_repr hp
  obtain ⟨v,rfl,hv⟩ := exists_bounded_repr hq
  have product : ofPolynomial u*ofPolynomial v = ofPolynomial (multiply u v) := by
    apply ext_value
    intro t
    exact (evaluate_multiply t.val t.property u v).symm
  rw [product,laurentCoefficient_ofPolynomial,laurentCoefficient_ofPolynomial,
    laurentCoefficient_ofPolynomial]
  exact coefficient_multiply_at_or_above hu hv he

theorem DegreeLE.mul {p q : Laurent} {a b : Int} (hp : DegreeLE p a) (hq : DegreeLE q b) :
    DegreeLE (p*q) (a+b) := by
  intro e above
  rw [laurentCoefficient_mul_at_or_above hp hq (by omega), ite_eq_right (by omega)]

theorem DegreeLE.mono {p : Laurent} {a b : Int} (h : DegreeLE p a) (ab : a ≤ b) :
    DegreeLE p b := fun e he => h e (by omega)

theorem DegreeLE.add {p q : Laurent} {a : Int} (hp : DegreeLE p a) (hq : DegreeLE q a) :
    DegreeLE (p+q) a := by
  intro e he
  rw [laurentCoefficient_add,hp e he,hq e he]
  rfl

theorem laurentCoefficient_of_int (c e : Int) :
    laurentCoefficient (Int.cast c : Laurent) e = if e = 0 then c else 0 := by
  have eq : (Int.cast c : Laurent) = ofPolynomial [(0,c)] := by
    apply ext_value
    intro t
    change (c : Rat) = evaluate t.val [(0,c)]
    simp [evaluate, Rat.mul_one, Rat.add_zero]
  rw [eq,laurentCoefficient_ofPolynomial]
  simp [coefficient]

theorem DegreeLE.intCast (c : Int) : DegreeLE (Int.cast c : Laurent) 0 := by
  intro e he
  rw [laurentCoefficient_of_int,ite_eq_right (by omega)]

theorem DegreeLE.one : DegreeLE (1 : Laurent) 0 := DegreeLE.intCast 1

theorem laurentCoefficient_neg (p : Laurent) (e : Int) :
    laurentCoefficient (-p) e = -laurentCoefficient p e := by
  have eq : -p = (Int.cast (-1 : Int) : Laurent)*p := by
    apply ext_value
    intro t
    change -p.val t = (-1 : Rat)*p.val t
    grind only
  rw [eq, laurentCoefficient_int_mul]
  omega

theorem DegreeLE.neg {p : Laurent} {a : Int} (hp : DegreeLE p a) : DegreeLE (-p) a := by
  intro e he
  rw [laurentCoefficient_neg,hp e he]
  rfl

theorem DegreeLE.sub {p q : Laurent} {a : Int} (hp : DegreeLE p a) (hq : DegreeLE q a) :
    DegreeLE (p-q) a := by
  rw [Ring.sub_eq_add_neg]
  exact hp.add hq.neg

theorem DegreeLE.int_mul {p : Laurent} {a : Int} (hp : DegreeLE p a) (c : Int) :
    DegreeLE ((Int.cast c : Laurent)*p) a := by
  intro e he
  rw [laurentCoefficient_int_mul,hp e he,Int.mul_zero]

theorem DegreeLE.pow {p : Laurent} {a : Int} (hp : DegreeLE p a) (n : Nat) :
    DegreeLE (p^n) (n*a) := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, Int.ofNat_zero, Int.zero_mul]
    exact DegreeLE.one
  | succ n ih =>
    rw [Semiring.pow_succ,Int.natCast_succ,Int.add_mul,Int.one_mul]
    exact ih.mul hp

theorem laurentCoefficient_pow_at_degree {p : Laurent} {a : Int} (hp : DegreeLE p a) (n : Nat) :
    laurentCoefficient (p^n) (n*a) = laurentCoefficient p a ^ n := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero,Semiring.pow_zero,Int.ofNat_zero,Int.zero_mul]
    exact laurentCoefficient_of_int 1 0
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ,Int.natCast_succ,Int.add_mul,Int.one_mul,
      laurentCoefficient_mul_at_or_above (hp.pow n) hp (Int.le_refl _),ite_eq_left rfl,ih]

/-- A nonzero coefficient lies at or below a highest nonzero coefficient. -/
theorem exists_highest_degree {p : Laurent} {e : Int} (hne : laurentCoefficient p e ≠ 0) :
    ∃ d : Int, e ≤ d ∧ laurentCoefficient p d ≠ 0 ∧ DegreeLE p d := by
  obtain ⟨list,expr⟩ := p.property
  have repr : p = ofPolynomial list := ext_value fun t => congrFun expr t
  let keys := (list.map Prod.fst).filter fun d => decide (laurentCoefficient p d ≠ 0)
  have mem_of_nonzero (d : Int) (hn : laurentCoefficient p d ≠ 0) : d ∈ keys := by
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true hn⟩
    apply Classical.byContradiction
    intro absent
    rw [repr,laurentCoefficient_ofPolynomial,coefficient_eq_zero_of_absent list d absent] at hn
    exact hn rfl
  have mem := mem_of_nonzero e hne
  have nonempty : keys ≠ [] := List.ne_nil_of_mem mem
  let d := keys.max nonempty
  have highest : d ∈ keys := List.max_mem nonempty
  refine ⟨d,List.le_max_of_mem mem,of_decide_eq_true (List.mem_filter.mp highest).2,?_⟩
  intro j hj
  apply Classical.byContradiction
  intro hj0
  exact (Int.not_le.mpr hj) (List.le_max_of_mem (mem_of_nonzero j hj0))

/-- Scale and translate the Laurent exponents by `scale * e + shift`. -/
def reindex (p : Polynomial) (scale shift : Int) : Polynomial :=
  p.map fun (e,c) => (scale*e+shift,c)

theorem coefficient_reindex (p : Polynomial) {scale : Int} (nz : scale ≠ 0) (shift e : Int) :
    coefficient (reindex p scale shift) (scale*e+shift) = coefficient p e := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    change (if scale*e+shift = scale*d+shift then c else 0)+
      coefficient (reindex p scale shift) (scale*e+shift) = _
    rw [ih]
    have same : scale*e+shift = scale*d+shift ↔ e = d := by
      constructor
      · intro h
        have prod : scale*(e-d) = 0 := by grind only
        have := (Int.mul_eq_zero.mp prod).resolve_left nz
        omega
      · intro h
        rw [h]
    simp only [same]
    rfl

theorem coefficient_reindex_eq_zero (p : Polynomial) (scale shift e : Int)
    (absent : ∀ d : Int, e ≠ scale*d+shift) : coefficient (reindex p scale shift) e = 0 := by
  apply coefficient_eq_zero_of_absent
  intro mem
  obtain ⟨x,hx,key⟩ := List.mem_map.mp mem
  obtain ⟨⟨d,c⟩,_,rfl⟩ := List.mem_map.mp hx
  exact absent d key.symm

end Jones.SparseLaurent
