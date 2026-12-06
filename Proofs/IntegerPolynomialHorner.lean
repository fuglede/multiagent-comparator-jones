import Init.Grind

/-!
# Executable integer polynomials

Coefficients are stored in ascending degree order. Evaluation preserves
addition, subtraction, and multiplication without requiring canonical
coefficient lists. Removing initial zero coefficients isolates a constant
that every nonzero integer root must divide.
-/

namespace Jones

/-- Integer coefficients in ascending degree order. -/
structure HornerPolynomial where
  coefficients : List Int

namespace HornerPolynomial

/-- Embed a constant. -/
def const (c : Int) : HornerPolynomial := ⟨[c]⟩

private def evaluate (x : Int) : List Int → Int
  | [] => 0
  | c :: tail => c + x * evaluate x tail

/-- Evaluate by Horner's rule. -/
def eval (x : Int) (p : HornerPolynomial) : Int := evaluate x p.coefficients

private def addCoefficients : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addCoefficients p q

private def scaleCoefficients (a : Int) (q : List Int) : List Int := q.map (a * ·)

private def mulCoefficients : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => addCoefficients (scaleCoefficients a q) (0 :: mulCoefficients p q)

instance : Add HornerPolynomial := ⟨fun p q => ⟨addCoefficients p.coefficients q.coefficients⟩⟩
instance : Sub HornerPolynomial :=
  ⟨fun p q => ⟨addCoefficients p.coefficients (scaleCoefficients (-1) q.coefficients)⟩⟩
instance : Mul HornerPolynomial := ⟨fun p q => ⟨mulCoefficients p.coefficients q.coefficients⟩⟩

private theorem evaluate_add (x : Int) (p q : List Int) :
    evaluate x (addCoefficients p q) = evaluate x p + evaluate x q := by
  induction p generalizing q with
  | nil => simp [evaluate,addCoefficients]
  | cons a p ih =>
    cases q with
    | nil => simp [evaluate,addCoefficients]
    | cons b q =>
      simp only [evaluate,addCoefficients,ih,Int.mul_add]
      omega

private theorem evaluate_scale (x a : Int) (p : List Int) :
    evaluate x (scaleCoefficients a p) = a * evaluate x p := by
  induction p with
  | nil => simp [scaleCoefficients,evaluate]
  | cons b p ih =>
    change a*b + x*evaluate x (scaleCoefficients a p) = a*(b+x*evaluate x p)
    rw [ih]
    grind only

private theorem evaluate_mul (x : Int) (p q : List Int) :
    evaluate x (mulCoefficients p q) = evaluate x p * evaluate x q := by
  induction p with
  | nil => simp [mulCoefficients,evaluate]
  | cons a p ih =>
    simp only [mulCoefficients,evaluate_add,evaluate_scale,evaluate,ih]
    grind only

/-- Evaluation sends a constant polynomial to its coefficient. -/
@[simp] theorem eval_const (x a : Int) : eval x (const a) = a := by
  simp [eval,const,evaluate]

/-- Evaluation preserves addition. -/
@[simp] theorem eval_add (x : Int) (p q : HornerPolynomial) :
    eval x (p + q) = eval x p + eval x q := evaluate_add x p.coefficients q.coefficients

/-- Evaluation preserves subtraction. -/
@[simp] theorem eval_sub (x : Int) (p q : HornerPolynomial) :
    eval x (p - q) = eval x p - eval x q := by
  change evaluate x (addCoefficients p.coefficients (scaleCoefficients (-1) q.coefficients)) = _
  rw [evaluate_add,evaluate_scale]
  simp [eval,Int.sub_eq_add_neg]

/-- Evaluation preserves multiplication. -/
@[simp] theorem eval_mul (x : Int) (p q : HornerPolynomial) :
    eval x (p * q) = eval x p * eval x q := evaluate_mul x p.coefficients q.coefficients

/-- Evaluation of a quadratic stored as three coefficients. -/
@[simp] theorem eval_quadratic (x a b c : Int) :
    eval x ⟨[c,b,a]⟩ = (a*x+b)*x+c := by
  simp [eval,evaluate]
  grind only

private def firstNonzero : List Int → Int
  | [] => 0
  | c :: tail => if c = 0 then firstNonzero tail else c

/-- The coefficient of the lowest nonzero degree, or zero when every
coefficient vanishes. -/
def lowestCoefficient (p : HornerPolynomial) : Int := firstNonzero p.coefficients

private theorem firstNonzero_dvd (x : Int) (hx : x ≠ 0) (p : List Int)
    (root : evaluate x p = 0) : x ∣ firstNonzero p := by
  induction p with
  | nil => simp [firstNonzero]
  | cons c tail ih =>
    change c + x * evaluate x tail = 0 at root
    by_cases zero : c = 0
    · rw [zero,Int.zero_add] at root
      simpa only [firstNonzero,zero,ite_true] using ih ((Int.mul_eq_zero.mp root).resolve_left hx)
    · have h : c = x * (-evaluate x tail) := by
        rw [Int.mul_neg]
        omega
      simpa only [firstNonzero,zero,ite_false] using (show x ∣ c from ⟨_,h⟩)

/-- A nonzero integer root divides the coefficient of lowest nonzero degree. -/
theorem dvd_lowestCoefficient {x : Int} {p : HornerPolynomial} (hx : x ≠ 0)
    (root : eval x p = 0) : x ∣ lowestCoefficient p := firstNonzero_dvd x hx p.coefficients root

end HornerPolynomial
end Jones
