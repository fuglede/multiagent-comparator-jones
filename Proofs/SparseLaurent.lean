import Statement
import Init.Data.List.Lemmas

/-!
# Sparse integer Laurent polynomials

Operations store terms in increasing exponent order, combining equal exponents
and dropping zero terms. Coefficient lemmas use the sum over stored terms.
-/

namespace Jones.SparseLaurent

abbrev Polynomial := List (Int × Int)

def coefficient (poly : Polynomial) (e : Int) : Int :=
  (poly.map fun (d, a) => if e = d then a else 0).sum

/-- Deduplicating a list of degrees produces a duplicate-free list. -/
theorem nodup_eraseDups [BEq α] [LawfulBEq α] (ds : List α) : ds.eraseDups.Nodup := by
  cases ds with
  | nil => simp
  | cons d ds =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by ds.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private def consTerm (d a : Int) (poly : Polynomial) : Polynomial :=
  if a = 0 then poly else (d, a) :: poly

private theorem coefficient_consTerm (d a : Int) (poly : Polynomial) (e : Int) :
    coefficient (consTerm d a poly) e = coefficient poly e + (if e = d then a else 0) := by
  by_cases h : a = 0 <;> simp [consTerm, h, coefficient, Int.add_comm]

/-- Insert one monomial into a sparse polynomial. -/
def addTerm (d a : Int) : Polynomial → Polynomial
  | [] => consTerm d a []
  | (key, value) :: tail =>
    if d < key then consTerm d a ((key, value) :: tail)
    else if d = key then consTerm key (value + a) tail
    else (key, value) :: addTerm d a tail

theorem coefficient_addTerm (p : Polynomial) (d a e : Int) :
    coefficient (addTerm d a p) e = coefficient p e + (if e = d then a else 0) := by
  induction p with
  | nil => exact coefficient_consTerm d a [] e
  | cons term tail ih =>
    obtain ⟨key, value⟩ := term
    simp only [addTerm]
    split
    · exact coefficient_consTerm d a _ e
    · split
      · rename_i h
        subst d
        rw [coefficient_consTerm]
        change coefficient tail e + (if e = key then value + a else 0) =
          (if e = key then value else 0) + coefficient tail e + (if e = key then a else 0)
        by_cases he : e = key <;> simp [he] <;> omega
      · change (if e = key then value else 0) + coefficient (addTerm d a tail) e =
          (if e = key then value else 0) + coefficient tail e + (if e = d then a else 0)
        rw [ih]
        omega

/-- Add `scale * A^shift * right` to `left`. -/
def addShift (left right : Polynomial) (shift scale : Int) : Polynomial :=
  right.foldl (fun poly (d, a) => addTerm (d + shift) (scale * a) poly) left

theorem coefficient_addShift (left right : Polynomial) (shift scale e : Int) :
    coefficient (addShift left right shift scale) e =
      coefficient left e + scale * coefficient right (e - shift) := by
  induction right generalizing left with
  | nil => simp [addShift, coefficient]
  | cons term tail ih =>
    obtain ⟨d, a⟩ := term
    change coefficient (addShift (addTerm (d + shift) (scale * a) left) tail shift scale) e = _
    rw [ih, coefficient_addTerm]
    change coefficient left e + (if e = d + shift then scale * a else 0) +
      scale * coefficient tail (e - shift) =
      coefficient left e + scale * ((if e - shift = d then a else 0) +
        coefficient tail (e - shift))
    have same : e - shift = d ↔ e = d + shift := by omega
    simp only [same, Int.mul_add]
    by_cases h : e = d + shift <;> simp [h] <;> omega

/-- Multiply by the bracket loop factor `-A² - A⁻²`. -/
def timesLoop (p : Polynomial) : Polynomial :=
  addShift (addShift [] p 2 (-1)) p (-2) (-1)

theorem coefficient_timesLoop (p : Polynomial) (e : Int) :
    coefficient (timesLoop p) e = -coefficient p (e-2) - coefficient p (e+2) := by
  rw [timesLoop, coefficient_addShift, coefficient_addShift]
  change 0 + (-1) * coefficient p (e-2) + (-1) * coefficient p (e - -2) = _
  simp [Int.sub_eq_add_neg]

/-- Multiply a polynomial by `m` loop factors. -/
def timesLoopPower (p : Polynomial) : Nat → Polynomial
  | 0 => p
  | m + 1 => timesLoop (timesLoopPower p m)

def loopPolynomial : Nat → Polynomial := timesLoopPower [(0, 1)]

theorem coefficient_loopPolynomial (m : Nat) (e : Int) :
    coefficient (loopPolynomial m) e = loopPowerCoefficient m e := by
  induction m generalizing e with
  | zero => simp [loopPolynomial, timesLoopPower, coefficient, loopPowerCoefficient, oneCoefficient]
  | succ m ih =>
    change coefficient (timesLoop (loopPolynomial m)) e = _
    rw [coefficient_timesLoop, ih, ih]
    rfl

end Jones.SparseLaurent
