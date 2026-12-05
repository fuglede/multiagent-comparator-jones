import Statement

/-!
# A finite interval for testing the unit Jones condition

Every normalized bracket state contributes a shifted loop power. Take the
smallest interval containing their support intervals and zero. The endpoints
are computed before summing coefficients, so cancellation can make the actual
support smaller.
-/

namespace Jones.CoefficientSupport

/-- The factor `(-A² - A⁻²)^m` only uses powers between `-2m` and `2m`. -/
theorem loopPowerCoefficient_outside (m : Nat) (e : Int)
    (h : e < -(2 * (m : Int)) ∨ 2 * (m : Int) < e) :
    loopPowerCoefficient m e = 0 := by
  induction m generalizing e with
  | zero =>
    have hne : e ≠ 0 := by omega
    simp [loopPowerCoefficient, oneCoefficient, hne]
  | succ m ih =>
    rw [loopPowerCoefficient, ih (e - 2) (by omega), ih (e + 2) (by omega)]
    rfl

private structure Term where
  loops : Nat
  center : Int

private def Term.lower (term : Term) : Int :=
  term.center - 2 * term.loops

private def Term.upper (term : Term) : Int :=
  term.center + 2 * term.loops

private def writhe (b : Braid) : Int :=
  (b.word.map fun c => c.sign.exponent).sum

private def normalizedTerms (b : Braid) (w : Int) : List Term :=
  (bracketStates b.word).map fun (rows, exponent) =>
    ⟨componentCount rows - 1, exponent - 3 * w⟩

private def evaluate (terms : List Term) (w : Int) (e : Int) : Int :=
  let sign : Int := if w % 2 = 0 then 1 else -1
  sign * (terms.map fun term => loopPowerCoefficient term.loops (e - term.center)).sum

private theorem evaluate_eq (b : Braid) (e : Int) :
    evaluate (normalizedTerms b (writhe b)) (writhe b) e = jonesCoefficient b e := by
  simp only [evaluate, normalizedTerms, writhe, List.map_map, jonesCoefficient]
  congr 2
  apply List.map_congr_left
  rintro ⟨rows, exp⟩ _
  change loopPowerCoefficient (componentCount rows - 1)
      (e - (exp - 3 * (b.word.map fun c => c.sign.exponent).sum)) =
    loopPowerCoefficient (componentCount rows - 1)
      (e + 3 * (b.word.map fun c => c.sign.exponent).sum - exp)
  congr 1
  omega

private def interval (terms : List Term) : Int × Int :=
  ((0 :: terms.map Term.lower).min (by simp), (0 :: terms.map Term.upper).max (by simp))

/-- The least interval containing zero and the support interval of each
normalized bracket term. -/
def exponentInterval (b : Braid) : Int × Int :=
  interval (normalizedTerms b (writhe b))

private theorem interval_has_zero (terms : List Term) :
    (interval terms).1 ≤ 0 ∧ 0 ≤ (interval terms).2 := by
  exact ⟨List.min_le_of_mem (List.mem_cons_self ..), List.le_max_of_mem (List.mem_cons_self ..)⟩

theorem exponentInterval_has_zero (b : Braid) :
    (exponentInterval b).1 ≤ 0 ∧ 0 ≤ (exponentInterval b).2 :=
  interval_has_zero _

private theorem interval_contains_term {terms : List Term} {term : Term} (h : term ∈ terms) :
    (interval terms).1 ≤ term.lower ∧ term.upper ≤ (interval terms).2 := by
  exact ⟨List.min_le_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem h)),
    List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem h))⟩

private theorem sum_map_zero (terms : List α) (f : α → Int)
    (h : ∀ term ∈ terms, f term = 0) : (terms.map f).sum = 0 := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    rw [List.map_cons, List.sum_cons, h term (by simp), ih]
    · rfl
    · intro other ho
      exact h other (List.mem_cons_of_mem term ho)

/-- Coefficients vanish strictly outside the interval, for every braid. -/
theorem jonesCoefficient_outside (b : Braid) (e : Int)
    (h : e < (exponentInterval b).1 ∨ (exponentInterval b).2 < e) :
    jonesCoefficient b e = 0 := by
  rw [← evaluate_eq]
  unfold evaluate
  rw [sum_map_zero, Int.mul_zero]
  intro term ht
  have ⟨hlo, hhi⟩ := interval_contains_term ht
  unfold exponentInterval at h
  unfold Term.lower at hlo
  unfold Term.upper at hhi
  apply loopPowerCoefficient_outside
  omega

/-- Backward propagation along a positive step from a finite upper bound. -/
theorem zero_above_of_step {f : Int → Int} (step bound cut : Int)
    (positive : 0 < step) (vanish : ∀ e, bound < e → f e = 0)
    (prev : ∀ e, cut < e → f (e+step) = 0 → f e = 0) :
    ∀ e, cut < e → f e = 0 := by
  have descend (k : Nat) (e : Int) (above : cut < e)
      (zero : f (e+step*(k : Int)) = 0) : f e = 0 := by
    induction k generalizing e with
    | zero => simpa using zero
    | succ k ih =>
      apply prev e above
      apply ih (e+step) (by omega)
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at zero
      rw [show e + (step * (k : Int) + step) = e + step + step * (k : Int) by omega] at zero
      exact zero
  intro e above
  let k := (bound-e+1).toNat
  have distance : (k : Int) ≤ step * (k : Int) := by
    simpa using Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ step by omega)
      (show 0 ≤ (k : Int) by omega)
  have beyond : bound < e + step * (k : Int) := by
    dsimp [k] at distance ⊢
    omega
  exact descend k e above (vanish _ beyond)

/-- Two functions with a periodic difference agree if they agree above a bound. -/
theorem eq_of_periodic_difference {f g : Int → Int} (step bound : Int)
    (positive : 0 < step) (vanish : ∀ e, bound < e → f e = g e)
    (period : ∀ e, f e - g e = f (e+step) - g (e+step)) : f = g := by
  funext e
  have zero := zero_above_of_step (f := fun x => f x - g x) step bound (e-1) positive
    (fun x hx => Int.sub_eq_zero.mpr (vanish x hx))
    (fun x _ hx => (period x).trans hx) e (by omega)
  exact Int.sub_eq_zero.mp zero

/-- Exact finite checker. The loop counts and shifted centers are computed once. -/
def checkUnitJones (b : Braid) : Bool :=
  let w := writhe b
  let terms := normalizedTerms b w
  let (lo, hi) := interval terms
  (List.range (hi - lo + 1).toNat).all fun k =>
    let e := lo + (k : Int)
    evaluate terms w e == oneCoefficient e

/-- The finite check and the challenge's unit-polynomial hypothesis are
equivalent as propositions. -/
theorem checkUnitJones_eq_true_iff (b : Braid) :
    checkUnitJones b = true ↔ jonesCoefficient b = oneCoefficient := by
  let lo := (exponentInterval b).1
  let hi := (exponentInterval b).2
  have ⟨hlo, hhi⟩ : lo ≤ 0 ∧ 0 ≤ hi := exponentInterval_has_zero b
  change ((List.range (hi - lo + 1).toNat).all fun k =>
    evaluate (normalizedTerms b (writhe b)) (writhe b) (lo + (k : Int)) ==
      oneCoefficient (lo + (k : Int))) = true ↔ _
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, evaluate_eq]
  constructor
  · intro test
    funext e
    by_cases h : lo ≤ e ∧ e ≤ hi
    · let k := (e - lo).toNat
      have hk : k < (hi - lo + 1).toNat := by omega
      have he : lo + (k : Int) = e := by omega
      simpa only [he] using test k hk
    · have houtside : e < lo ∨ hi < e := by omega
      have hne : e ≠ 0 := by omega
      rw [jonesCoefficient_outside b e houtside]
      simp [oneCoefficient, hne]
  · intro eq k _
    rw [eq]

example : checkUnitJones unknot = true := by decide

private def stabilizedUnknot (sign : Sign) : Braid := ⟨1, [⟨0, sign⟩]⟩

example : checkUnitJones (stabilizedUnknot .positive) = true := by decide
example : checkUnitJones (stabilizedUnknot .negative) = true := by decide

private def trefoil (sign : Sign) : Braid := ⟨1, List.replicate 3 ⟨0, sign⟩⟩

example : checkUnitJones (trefoil .positive) = false := by decide
example : checkUnitJones (trefoil .negative) = false := by decide

end Jones.CoefficientSupport
