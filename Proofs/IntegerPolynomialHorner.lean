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

/-- Multiply every coefficient by an integer. -/
def scale (a : Int) (p : HornerPolynomial) : HornerPolynomial :=
  ⟨scaleCoefficients a p.coefficients⟩

/-- Coefficient scaling is multiplication after specialization. -/
@[simp] theorem eval_scale (x a : Int) (p : HornerPolynomial) :
    eval x (scale a p) = a * eval x p := evaluate_scale x a p.coefficients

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

-- The absolute leading coefficient and the largest absolute coefficient below it.
private def leadingAndLower : List Int → Nat × Nat
  | [] => (0, 0)
  | c :: tail =>
    let (a, m) := leadingAndLower tail
    if a = 0 then (c.natAbs, 0) else (a, max m c.natAbs)

private theorem evaluate_zero_of_leading_zero (x : Int) (p : List Int)
    (zero : (leadingAndLower p).1 = 0) : evaluate x p = 0 := by
  induction p with
  | nil => rfl
  | cons c tail ih =>
    by_cases h : (leadingAndLower tail).1 = 0
    · have hc : c = 0 := Int.natAbs_eq_zero.mp (by simpa [leadingAndLower,h] using zero)
      simp [evaluate,hc,ih h]
    · simp [leadingAndLower,h] at zero

private theorem leading_le_evaluate (x : Int) (p : List Int)
    (dominates : (leadingAndLower p).1 + (leadingAndLower p).2 ≤ x.natAbs * (leadingAndLower p).1) :
    (leadingAndLower p).1 ≤ (evaluate x p).natAbs := by
  induction p with
  | nil => simp [leadingAndLower,evaluate]
  | cons c tail ih =>
    by_cases h : (leadingAndLower tail).1 = 0
    · simp [leadingAndLower,h,evaluate,evaluate_zero_of_leading_zero x tail h]
    · simp only [leadingAndLower,h,ite_false] at dominates ⊢
      have lowerTail := Nat.le_max_left (leadingAndLower tail).2 c.natAbs
      have lowerHead := Nat.le_max_right (leadingAndLower tail).2 c.natAbs
      have tailDominates : (leadingAndLower tail).1 + (leadingAndLower tail).2 ≤
          x.natAbs * (leadingAndLower tail).1 := by omega
      have lowerProduct := Nat.mul_le_mul_left x.natAbs (ih tailDominates)
      have split : x * evaluate x tail = evaluate x (c :: tail) + (-c) := by simp [evaluate]; omega
      have triangle := Int.natAbs_add_le (evaluate x (c :: tail)) (-c)
      rw [← split, Int.natAbs_mul, Int.natAbs_neg] at triangle
      omega

/-- A bound for the absolute values of integer roots, or `none` when
all coefficients vanish. -/
def integerRootBound (p : HornerPolynomial) : Option Nat :=
  let (a, m) := leadingAndLower p.coefficients
  if a = 0 then none else some (1 + m / a)

/-- An integer root of a polynomial with a finite bound lies in its
closed interval centered at zero. -/
theorem natAbs_le_of_rootBound {p : HornerPolynomial} {x : Int} {B : Nat}
    (bound : p.integerRootBound = some B) (root : eval x p = 0) : x.natAbs ≤ B := by
  let a := (leadingAndLower p.coefficients).1
  let m := (leadingAndLower p.coefficients).2
  change (if a = 0 then none else some (1 + m / a)) = some B at bound
  have ha : a ≠ 0 := by
    intro zero
    simp [zero] at bound
  have value : B = 1 + m / a := by simpa [ha, eq_comm] using bound
  apply Classical.byContradiction
  intro outside
  have wide : 1 + (1 + m / a) ≤ x.natAbs := by omega
  have mul := Nat.mul_le_mul_right a wide
  simp only [Nat.add_mul, Nat.one_mul] at mul
  rw [Nat.mul_comm x.natAbs a] at mul
  have division := Nat.div_add_mod' m a
  have rem := Nat.mod_lt m (Nat.pos_of_ne_zero ha)
  have dominates : a + m ≤ x.natAbs * a := by
    rw [Nat.mul_comm x.natAbs a]
    omega
  have lower : a ≤ (eval x p).natAbs := leading_le_evaluate x p.coefficients dominates
  simp [root] at lower
  omega

/-- Enumerate the integer roots of a polynomial with a nonzero coefficient.
The zero polynomial has no finite root list and returns `none`. -/
def integerRoots (p : HornerPolynomial) : Option (List Int) :=
  p.integerRootBound.map fun B =>
    ((List.range (2 * B + 1)).map fun n : Nat => (n : Int) - B).filter fun x => eval x p == 0

/-- Membership in the finite list agrees with evaluation at an integer. -/
theorem mem_integerRoots {p : HornerPolynomial} {roots : List Int} {x : Int}
    (found : p.integerRoots = some roots) : x ∈ roots ↔ eval x p = 0 := by
  unfold integerRoots at found
  cases h : p.integerRootBound with
  | none => simp [h] at found
  | some B =>
    simp only [h, Option.map_some, Option.some.injEq] at found
    subst roots
    constructor
    · intro mem
      exact beq_iff_eq.mp (List.mem_filter.mp mem).2
    · intro zero
      have within := natAbs_le_of_rootBound h zero
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨(x+B).toNat, List.mem_range.mpr ?_, ?_⟩, beq_iff_eq.mpr zero⟩ <;> omega

-- The absolute leading term and the sum of the absolute lower terms at a radius.
private def envelope (radius : Nat) : List Int → Nat × Nat
  | [] => (0,0)
  | c::cs =>
    let (leading,lower) := envelope radius cs
    if leading = 0 then (c.natAbs,0) else (radius*leading,c.natAbs+radius*lower)

private theorem envelope_zero_of_eval (x : Int) (xNz : x.natAbs ≠ 0) (p : List Int)
    (zero : (envelope x.natAbs p).1 = 0) : evaluate x p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : (envelope x.natAbs cs).1 = 0
    · have hc : c = 0 := Int.natAbs_eq_zero.mp (by simpa [envelope,h] using zero)
      simp [evaluate,hc,ih h]
    · simp [envelope,h,Nat.mul_eq_zero,xNz] at zero

private theorem leading_le_abs_add_lower (x : Int) (xNz : x.natAbs ≠ 0) (p : List Int) :
    (envelope x.natAbs p).1 ≤ (evaluate x p).natAbs + (envelope x.natAbs p).2 := by
  induction p with
  | nil => simp [envelope,evaluate]
  | cons c cs ih =>
    by_cases h : (envelope x.natAbs cs).1 = 0
    · simp [envelope,h,evaluate,envelope_zero_of_eval x xNz cs h]
    · simp only [envelope,h,ite_false]
      have scaled := Nat.mul_le_mul_left x.natAbs ih
      rw [Nat.mul_add,← Int.natAbs_mul] at scaled
      have split : x * evaluate x cs = evaluate x (c::cs) + (-c) := by simp [evaluate]; omega
      have triangle := Int.natAbs_add_le (evaluate x (c::cs)) (-c)
      rw [← split,Int.natAbs_neg] at triangle
      omega

private theorem envelope_compare (a b : Nat) (aPos : 0 < a) (ab : a ≤ b) (p : List Int) :
    ((envelope a p).1 = 0 ↔ (envelope b p).1 = 0) ∧
    (envelope a p).1 ≤ (envelope b p).1 ∧
    (envelope b p).2 * (envelope a p).1 ≤ (envelope a p).2 * (envelope b p).1 := by
  have bPos : 0 < b := Nat.lt_of_lt_of_le aPos ab
  induction p with
  | nil => simp [envelope]
  | cons c cs ih =>
    obtain ⟨eqZero,leLeading,leWeighted⟩ := ih
    by_cases small : (envelope a cs).1 = 0
    · simp [envelope,small,eqZero.mp small]
    · have big : (envelope b cs).1 ≠ 0 := fun h => small (eqZero.mpr h)
      simp only [envelope,small,big,ite_false]
      have aNz : a ≠ 0 := Nat.ne_of_gt aPos
      have bNz : b ≠ 0 := Nat.ne_of_gt bPos
      have main := Nat.mul_le_mul ab leLeading
      refine ⟨by simp [Nat.mul_eq_zero,small,big,aNz,bNz],main,?_⟩
      rw [Nat.add_mul,Nat.add_mul]
      apply Nat.add_le_add (Nat.mul_le_mul_left c.natAbs main)
      calc
        b*(envelope b cs).2*(a*(envelope a cs).1) =
            (a*b)*((envelope b cs).2*(envelope a cs).1) := by ac_rfl
        _ ≤ (a*b)*((envelope a cs).2*(envelope b cs).1) := Nat.mul_le_mul_left _ leWeighted
        _ = a*(envelope a cs).2*(b*(envelope b cs).1) := by ac_rfl

/-- Test whether the magnitude of the leading term exceeds the sum of
the magnitudes of all lower terms at the given positive radius. -/
def leadingDominates (p : HornerPolynomial) (radius : Nat) : Bool :=
  if radius = 0 then false else
    let (leading,lower) := envelope radius p.coefficients
    lower < leading

/-- If the leading term dominates at the specified radius, every
integer root lies strictly inside that radius. -/
theorem natAbs_lt_of_leadingDominates {p : HornerPolynomial} {x : Int} {radius : Nat}
    (dominates : p.leadingDominates radius = true) (root : p.eval x = 0) :
    x.natAbs < radius := by
  by_cases zero : radius = 0
  · simp [leadingDominates,zero] at dominates
  have radiusPos : 0 < radius := Nat.pos_of_ne_zero zero
  have small : (envelope radius p.coefficients).2 < (envelope radius p.coefficients).1 := by
    simpa [leadingDominates,zero] using dominates
  apply Classical.byContradiction
  intro outside
  have ab : radius ≤ x.natAbs := by omega
  obtain ⟨_,main,weighted⟩ := envelope_compare radius x.natAbs radiusPos ab p.coefficients
  have bigPos : 0 < (envelope x.natAbs p.coefficients).1 := by omega
  have strict := Nat.mul_lt_mul_of_pos_right small bigPos
  have lt : (envelope x.natAbs p.coefficients).2 * (envelope radius p.coefficients).1 <
      (envelope x.natAbs p.coefficients).1 * (envelope radius p.coefficients).1 := by
    rw [Nat.mul_comm (envelope x.natAbs p.coefficients).1]
    exact Nat.lt_of_le_of_lt weighted strict
  have strictTail : (envelope x.natAbs p.coefficients).2 < (envelope x.natAbs p.coefficients).1 :=
    Nat.lt_of_mul_lt_mul_right lt
  have point := leading_le_abs_add_lower x (by omega) p.coefficients
  change evaluate x p.coefficients = 0 at root
  rw [root] at point
  simp at point
  omega

end HornerPolynomial
end Jones
