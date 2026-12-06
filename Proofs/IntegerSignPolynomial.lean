import Init.Grind

/-! Integer polynomial sign certificates on nonnegative variables. -/

namespace Jones

/-- A sum of integer multiples of products of variables. Variables in a
monomial are kept in ascending order by the arithmetic operations. -/
structure IntegerSignPolynomial where
  terms : List (List Nat × Int)

namespace IntegerSignPolynomial

private abbrev Terms := List (List Nat × Int)

private def evalMonomial (x : Nat → Int) : List Nat → Int
  | [] => 1
  | i::rest => x i*evalMonomial x rest

private def evalTerms (x : Nat → Int) : Terms → Int
  | [] => 0
  | (key,value)::rest => value*evalMonomial x key+evalTerms x rest

/-- Evaluate by substituting the supplied values for the variables. -/
def eval (x : Nat → Int) (p : IntegerSignPolynomial) : Int := evalTerms x p.terms

/-- The constant polynomial. -/
def const (value : Int) : IntegerSignPolynomial := ⟨[([],value)]⟩

/-- The indexed variable. -/
def var (i : Nat) : IntegerSignPolynomial := ⟨[([i],1)]⟩

@[simp] theorem eval_const (x : Nat → Int) (value : Int) : (const value).eval x = value := by
  simp [eval,const,evalTerms,evalMonomial]

@[simp] theorem eval_var (x : Nat → Int) (i : Nat) : (var i).eval x = x i := by
  simp [eval,var,evalTerms,evalMonomial]

private def insertVariable (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::rest => if i ≤ j then i::j::rest else j::insertVariable i rest

private theorem evalMonomial_insert (x : Nat → Int) (i : Nat) (m : List Nat) :
    evalMonomial x (insertVariable i m) = x i*evalMonomial x m := by
  induction m with
  | nil => rfl
  | cons j rest ih =>
    by_cases h : i ≤ j
    · simp [insertVariable,h,evalMonomial]
    · simp only [insertVariable,h,ite_false,evalMonomial,ih]
      ac_rfl

private def mulMonomial (a b : List Nat) : List Nat :=
  a.foldr insertVariable b

private theorem evalMonomial_mul (x : Nat → Int) (a b : List Nat) :
    evalMonomial x (mulMonomial a b) = evalMonomial x a*evalMonomial x b := by
  induction a with
  | nil => simp [mulMonomial,evalMonomial]
  | cons i rest ih =>
    change evalMonomial x (insertVariable i (mulMonomial rest b)) = _
    rw [evalMonomial_insert,ih,evalMonomial,Int.mul_assoc]

private def insertTerm (key : List Nat) (value : Int) : Terms → Terms
  | [] => if value = 0 then [] else [(key,value)]
  | (k,v)::rest =>
    if key=k then
      if value+v=0 then rest else (k,value+v)::rest
    else (k,v)::insertTerm key value rest

private theorem evalTerms_insert (x : Nat → Int) (key : List Nat) (value : Int) (terms : Terms) :
    evalTerms x (insertTerm key value terms) = value*evalMonomial x key+evalTerms x terms := by
  induction terms with
  | nil => by_cases h : value = 0 <;> simp [insertTerm,h,evalTerms]
  | cons term rest ih =>
    obtain ⟨k,v⟩ := term
    by_cases same : key=k
    · subst k
      simp only [insertTerm,ite_true]
      split
      · rename_i cancel
        simp only [evalTerms]
        rw [← Int.add_assoc,← Int.add_mul,cancel,Int.zero_mul,Int.zero_add]
      · simp [evalTerms,Int.add_mul,Int.add_assoc]
    · simp only [insertTerm,same,ite_false,evalTerms,ih]
      ac_rfl

private def addTerms (a b : Terms) : Terms :=
  a.foldr (fun term tail => insertTerm term.1 term.2 tail) b

private theorem evalTerms_add (x : Nat → Int) (a b : Terms) :
    evalTerms x (addTerms a b) = evalTerms x a+evalTerms x b := by
  induction a with
  | nil => simp [addTerms,evalTerms]
  | cons head rest ih =>
    obtain ⟨key,value⟩ := head
    change evalTerms x (insertTerm key value (addTerms rest b)) = _
    rw [evalTerms_insert,ih,evalTerms,Int.add_assoc]

private def negTerms (p : Terms) : Terms :=
  p.map fun (key,value) => (key,-value)

private theorem evalTerms_neg (x : Nat → Int) (p : Terms) :
    evalTerms x (negTerms p) = -evalTerms x p := by
  induction p with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key,value⟩ := head
    change (-value)*evalMonomial x key + evalTerms x (negTerms rest) = _
    rw [ih,evalTerms,Int.neg_mul]
    omega

private def mulTerm (key : List Nat) (value : Int) (p : Terms) : Terms :=
  p.map fun (other,coeff) => (mulMonomial key other,value*coeff)

private theorem evalTerms_mulTerm (x : Nat → Int) (key : List Nat) (value : Int) (p : Terms) :
    evalTerms x (mulTerm key value p) = value*evalMonomial x key*evalTerms x p := by
  induction p with
  | nil => simp [mulTerm,evalTerms]
  | cons head rest ih =>
    obtain ⟨other,coeff⟩ := head
    change (value*coeff)*evalMonomial x (mulMonomial key other) + evalTerms x (mulTerm key value rest) = _
    rw [evalMonomial_mul,ih,evalTerms,Int.mul_add]
    ac_rfl

private def mulTerms (a b : Terms) : Terms :=
  a.foldr (fun term tail => addTerms (mulTerm term.1 term.2 b) tail) []

private theorem evalTerms_mul (x : Nat → Int) (a b : Terms) :
    evalTerms x (mulTerms a b) = evalTerms x a*evalTerms x b := by
  induction a with
  | nil => simp [mulTerms,evalTerms]
  | cons head rest ih =>
    obtain ⟨key,value⟩ := head
    change evalTerms x (addTerms (mulTerm key value b) (mulTerms rest b)) = _
    rw [evalTerms_add,evalTerms_mulTerm,ih,evalTerms,Int.add_mul]

instance : Add IntegerSignPolynomial := ⟨fun a b => ⟨addTerms a.terms b.terms⟩⟩
instance : Neg IntegerSignPolynomial := ⟨fun p => ⟨negTerms p.terms⟩⟩
instance : Sub IntegerSignPolynomial := ⟨fun a b => a + (-b)⟩
instance : Mul IntegerSignPolynomial := ⟨fun a b => ⟨mulTerms a.terms b.terms⟩⟩

@[simp] theorem eval_add (x : Nat → Int) (a b : IntegerSignPolynomial) :
    (a+b).eval x = a.eval x+b.eval x := evalTerms_add x _ _

@[simp] theorem eval_neg (x : Nat → Int) (a : IntegerSignPolynomial) :
    (-a).eval x = -a.eval x := evalTerms_neg x _

@[simp] theorem eval_sub (x : Nat → Int) (a b : IntegerSignPolynomial) :
    (a-b).eval x = a.eval x-b.eval x := by
  change (a+(-b)).eval x = _
  simp [Int.sub_eq_add_neg]

@[simp] theorem eval_mul (x : Nat → Int) (a b : IntegerSignPolynomial) :
    (a*b).eval x = a.eval x*b.eval x := evalTerms_mul x _ _

private def constantTerms : Terms → Int
  | [] => 0
  | (key,value)::rest => (if key=[] then value else 0)+constantTerms rest

private theorem evalMonomial_nonneg (x : Nat → Int) (signs : ∀ i, 0 ≤ x i) (key : List Nat) :
    0 ≤ evalMonomial x key := by
  induction key with
  | nil => simp [evalMonomial]
  | cons i rest ih => exact Int.mul_nonneg (signs i) ih

private theorem constantTerms_le_eval (x : Nat → Int) (signs : ∀ i, 0 ≤ x i) (p : Terms)
    (coeffs : p.all (fun t => 0 ≤ t.2) = true) : constantTerms p ≤ evalTerms x p := by
  induction p with
  | nil => simp [constantTerms,evalTerms]
  | cons term rest ih =>
    obtain ⟨key,value⟩ := term
    obtain ⟨coef,tail⟩ := Bool.and_eq_true_iff.mp coeffs
    change decide (0 ≤ value) = true at coef
    have le := ih tail
    cases key with
    | nil => simpa [evalTerms,evalMonomial,constantTerms] using Int.add_le_add_left le value
    | cons i others =>
      have nonneg := Int.mul_nonneg (of_decide_eq_true coef) (evalMonomial_nonneg x signs (i::others))
      simp only [constantTerms,evalTerms,List.cons_ne_nil,ite_false,Int.zero_add]
      omega

/-- Certify strict positivity by nonnegative coefficients and a positive
constant term. -/
def positive (p : IntegerSignPolynomial) : Bool :=
  0 < constantTerms p.terms && p.terms.all (fun t => 0 ≤ t.2)

theorem eval_pos_of_positive (x : Nat → Int) (signs : ∀ i, 0 ≤ x i)
    (p : IntegerSignPolynomial) (checked : p.positive = true) : 0 < p.eval x := by
  obtain ⟨base,coeffs⟩ := Bool.and_eq_true_iff.mp checked
  exact Int.lt_of_lt_of_le (of_decide_eq_true base) (constantTerms_le_eval x signs _ coeffs)

end IntegerSignPolynomial
end Jones
