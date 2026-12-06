import Proofs.IntegerLaurentReciprocal

/-! Sparse Laurent polynomials whose exponents depend affinely on two integers. -/

namespace Jones.AffineLaurent

open SparseLaurent Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- The exponent `first*x + second*y + constant`. -/
structure Exponent where
  first : Int
  second : Int
  constant : Int
  deriving DecidableEq, BEq, Ord, Repr

def Exponent.degree (a : Exponent) (x y : Int) : Int := a.first*x+a.second*y+a.constant

def Exponent.fixed (c : Int) : Exponent := ⟨0,0,c⟩

instance : Add Exponent := ⟨fun a b => ⟨a.first+b.first,a.second+b.second,a.constant+b.constant⟩⟩

def Exponent.scale (k : Int) (a : Exponent) : Exponent := ⟨k*a.first,k*a.second,k*a.constant⟩

@[simp] theorem degree_fixed (c x y : Int) : (Exponent.fixed c).degree x y = c := by
  simp [Exponent.fixed,Exponent.degree]

@[simp] theorem degree_add (a b : Exponent) (x y : Int) : (a+b).degree x y = a.degree x y+b.degree x y := by
  change (a.first+b.first)*x+(a.second+b.second)*y+(a.constant+b.constant) = _
  simp only [Exponent.degree]
  grind only

@[simp] theorem degree_scale (k : Int) (a : Exponent) (x y : Int) :
    (a.scale k).degree x y = k*a.degree x y := by
  simp only [Exponent.scale,Exponent.degree]
  grind only

abbrev Terms := List (Exponent × Int)

/-- Lift an ordinary Laurent polynomial with constant exponents. -/
def fixed (p : Polynomial) : Terms := p.map fun (e,c) => (Exponent.fixed e,c)

/-- Specialize an affine Laurent polynomial. -/
def specialize (x y : Int) : Terms → Laurent
  | [] => 0
  | (e,c)::rest => (Int.cast c : Laurent)*monomial (e.degree x y)+specialize x y rest

/-- Specialization agrees with the sparse coefficient rule. -/
theorem specialize_eq_ofPolynomial (x y : Int) (p : Terms) :
    specialize x y p = ofPolynomial (p.map fun (e,c) => (e.degree x y,c)) := by
  apply ext_value
  intro t
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    rw [specialize,add_value,mul_value,intCast_value,monomial_value,ih]
    rfl

@[simp] theorem specialize_fixed (x y : Int) (p : Polynomial) : specialize x y (fixed p) = ofPolynomial p := by
  rw [specialize_eq_ofPolynomial]
  simp [fixed,List.map_map,Function.comp_def]

/-- Merge two ordered lists, combining terms with equal affine exponents. -/
def add : Terms → Terms → Terms
  | [], q => q
  | p, [] => p
  | t::p, u::q =>
    if t.1=u.1 then
      if t.2+u.2=0 then add p q else (t.1,t.2+u.2)::add p q
    else if compare t.1 u.1 = .lt then t::add p (u::q)
    else u::add (t::p) q
termination_by p q => p.length+q.length

private theorem specialize_add_aux (x y : Int) (p q : Terms) :
    specialize x y (add p q) = specialize x y p+specialize x y q := by
  match p, q with
  | [], _ => simp [add,specialize,AddCommMonoid.zero_add]
  | _::_, [] => simp [add,specialize,AddCommMonoid.add_zero]
  | (e,c)::p, (f,d)::q =>
    rw [add]
    by_cases same : e=f
    · subst f
      by_cases cancel : c+d=0
      · simp only [ite_eq_left True.intro,ite_eq_left cancel,specialize,
          specialize_add_aux x y p q]
        have sc : (Int.cast c : Laurent)+Int.cast d = 0 := by
          rw [← Ring.intCast_add,cancel,Ring.intCast_zero]
        grind only
      · simp only [ite_eq_left True.intro,ite_eq_right cancel,specialize,
          specialize_add_aux x y p q,Ring.intCast_add]
        grind only
    · by_cases order : compare e f = .lt
      · simp only [ite_eq_right same,ite_eq_left order,specialize_add_aux x y p ((f,d)::q),specialize]
        grind only
      · simp only [ite_eq_right same,ite_eq_right order,specialize_add_aux x y ((e,c)::p) q,specialize]
        grind only
termination_by p.length+q.length

theorem specialize_add (x y : Int) (p q : Terms) :
    specialize x y (add p q) = specialize x y p+specialize x y q := specialize_add_aux x y p q

/-- Translate exponents and scale coefficients by one affine term. -/
def shift (e : Exponent) (c : Int) (p : Terms) : Terms := p.map fun (f,d) => (e+f,c*d)

theorem specialize_shift (x y : Int) (e : Exponent) (c : Int) (p : Terms) :
    specialize x y (shift e c p) = ((Int.cast c : Laurent)*monomial (e.degree x y))*specialize x y p := by
  induction p with
  | nil => simp [shift,specialize,Semiring.mul_zero]
  | cons a p ih =>
    rcases a with ⟨f,d⟩
    change Int.cast (c*d)*monomial ((e+f).degree x y)+specialize x y (shift e c p) = _
    rw [ih,degree_add,monomial_add,Ring.intCast_mul]
    simp only [specialize,Semiring.left_distrib]
    grind only

/-- Multiply affine Laurent polynomials by adding their exponents. -/
def mul (p q : Terms) : Terms := p.foldr (fun (e,c) acc => add (shift e c q) acc) []

theorem specialize_mul (x y : Int) (p q : Terms) :
    specialize x y (mul p q) = specialize x y p*specialize x y q := by
  induction p with
  | nil => simp [mul,specialize,Semiring.zero_mul]
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    change specialize x y (add (shift e c q) (mul p q)) = _
    rw [specialize_add,specialize_shift,ih,specialize,Semiring.right_distrib]

/-- Substitute affine expressions for the two parameters of the exponent. -/
def rebase (a b : Exponent) (p : Terms) : Terms :=
  p.map fun (e,c) => (a.scale e.first+b.scale e.second+Exponent.fixed e.constant,c)

theorem specialize_rebase (x y : Int) (a b : Exponent) (p : Terms) :
    specialize x y (rebase a b p) = specialize (a.degree x y) (b.degree x y) p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    change (Int.cast c : Laurent)*monomial ((a.scale e.first+b.scale e.second+Exponent.fixed e.constant).degree x y)+
      specialize x y (rebase a b ts) = _
    rw [ih,degree_add,degree_add,degree_scale,degree_scale,degree_fixed]
    rfl

/-- Reverse every exponent, retaining the integer coefficients. -/
def reverseExponents (p : Terms) : Terms := p.map fun (e,c) => (e.scale (-1),c)

theorem specialize_reverseExponents (x y : Int) (p : Terms) :
    specialize x y (reverseExponents p) = reciprocal (specialize x y p) := by
  have constants (c : Int) : reciprocal (Int.cast c : Laurent) = Int.cast c := by
    apply ext_value
    intro t
    rfl
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨e,c⟩
    change Int.cast c*monomial ((e.scale (-1)).degree x y)+specialize x y (reverseExponents p) = _
    rw [ih,specialize,reciprocal_add,reciprocal_mul,constants,reciprocal_monomial,degree_scale,Int.neg_mul,Int.one_mul]

/-- The selected coefficient before specializing the exponents. -/
def coefficientAt (p : Terms) (leading : Exponent) : Int :=
  (p.map fun (e,c) => if e=leading then c else 0).sum

/-- Competing exponents have weakly smaller slopes and strictly smaller intercept. -/
def strictlyBelow (p : Terms) (leading : Exponent) : Bool :=
  p.all fun (e,_) => (decide (e=leading)) ||
    (e.first ≤ leading.first && e.second ≤ leading.second && e.constant < leading.constant)

/-- No other affine exponent can reach the selected coefficient on the nonnegative quadrant. -/
theorem specialize_leading_coefficient (x y : Int) (p : Terms) (leading : Exponent)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (below : strictlyBelow p leading = true) :
    laurentCoefficient (specialize x y p) (leading.degree x y) = coefficientAt p leading := by
  rw [specialize_eq_ofPolynomial,laurentCoefficient_ofPolynomial]
  simp only [coefficient,coefficientAt,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro t ht
  rcases t with ⟨e,c⟩
  by_cases same : e=leading
  · simp [same]
  have tested := List.all_eq_true.mp below _ ht
  simp only [decide_eq_false same,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at tested
  have lowX := Int.mul_le_mul_of_nonneg_right tested.1.1 nx
  have lowY := Int.mul_le_mul_of_nonneg_right tested.1.2 ny
  have low : e.degree x y < leading.degree x y := by unfold Exponent.degree; omega
  simp [same,Int.ne_of_gt low]

end Jones.AffineLaurent
