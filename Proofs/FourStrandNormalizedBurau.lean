import Proofs.FourStrandBurauDeterminant

/-!
# The normalized four-strand Burau determinant as a polynomial

For odd absolute writhe `2*n+1`, the normalized determinant of a unit-Jones
word is a polynomial in `s = t + t⁻¹`. We construct it using differences
of the symmetric trace powers from their values at `s = -1`.
-/

namespace Jones.TL₄

open SparseLaurent Lean.Grind

private def tracePower (t : Rat) (r : Int) : Rat := t^r+t^(-r)

private theorem tracePower_neg (t : Rat) (r : Int) : tracePower t (-r) = tracePower t r := by
  simp [tracePower, Rat.add_comm]

private theorem tracePower_mul (t : Rat) (ht : t ≠ 0) (r d : Int) :
    tracePower t d*tracePower t r = tracePower t (r+d)+tracePower t (r-d) := by
  unfold tracePower
  rw [show -(r+d) = -r + -d by omega, show -(r-d) = -r+d by omega, show r-d = r + -d by omega,
    Rat.zpow_add ht, Rat.zpow_add ht, Rat.zpow_add ht, Rat.zpow_add ht]
  grind

private theorem tracePower_one (t : Rat) : tracePower t 1 = t+t⁻¹ := by
  simp [tracePower, Field.zpow_neg_one]

private theorem tracePower_two (t : Rat) (ht : t ≠ 0) :
    tracePower t 2 = (t+t⁻¹)*(t+t⁻¹)-2 := by
  have cancel : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have h := tracePower_mul t ht 1 1
  change tracePower t 1*tracePower t 1 = tracePower t 2+tracePower t 0 at h
  simp only [tracePower_one, show tracePower t 0 = 2 by simp [tracePower, Rat.zpow_zero]; grind] at h
  grind

private def traceAtMinusOne (n : Nat) : Int := if n % 3 = 0 then 2 else -1
private def oddQuotientAtMinusOne (n : Nat) : Int := if n % 3 = 1 then -2 else 1

private theorem traceAtMinusOne_step (n : Nat) :
    traceAtMinusOne (n+2) = -traceAtMinusOne (n+1)-traceAtMinusOne n := by
  unfold traceAtMinusOne
  split <;> (try split) <;> (try split) <;> omega

private theorem oddQuotientAtMinusOne_step (n : Nat) :
    oddQuotientAtMinusOne (n+2) = -oddQuotientAtMinusOne (n+1)-oddQuotientAtMinusOne n := by
  unfold oddQuotientAtMinusOne
  split <;> (try split) <;> (try split) <;> omega

private theorem minusOne_sum (n : Nat) :
    traceAtMinusOne (n+1)+traceAtMinusOne n = oddQuotientAtMinusOne n := by
  unfold oddQuotientAtMinusOne traceAtMinusOne
  split <;> (try split) <;> (try split) <;> omega

/-- The quotient of the n-th symmetric trace power's difference at `-1`
by `s+1`, expressed as an integer polynomial in `s`. -/
private def traceDifference : Nat → Polynomial
  | 0 => []
  | 1 => [(0,1)]
  | n+2 => addShift (addShift [(0,traceAtMinusOne (n+1))] (traceDifference (n+1)) 1 1)
      (traceDifference n) 0 (-1)

/-- The quotient of the difference at `-1` of the odd trace power divided
by `s`, again divided by `s+1`. -/
private def oddQuotientDifference : Nat → Polynomial
  | 0 => []
  | 1 => [(0,-1),(1,1)]
  | n+2 =>
    let c := oddQuotientAtMinusOne (n+1)
    let previous := oddQuotientDifference (n+1)
    addShift (addShift (addShift [(0,-c),(1,c)] previous 2 1) previous 0 (-2))
      (oddQuotientDifference n) 0 (-1)

/-- The parameter `s = t + t⁻¹` is nonzero at every nonzero rational `t`. -/
private theorem sum_nonzero (t : Rat) (ht : t ≠ 0) : t+t⁻¹ ≠ 0 := by
  have cancel : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have square := OrderedRing.sq_nonneg (a := t)
  intro zero
  have multiplied := congrArg (t*·) zero
  grind

private theorem sum_add_one_nonzero (t : Rat) (ht : t ≠ 0) : t+t⁻¹+1 ≠ 0 := by
  have cancel : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have square := OrderedRing.sq_nonneg (a := 2*t+1)
  intro zero
  have multiplied := congrArg (t*·) zero
  grind

private theorem evaluate_constant (s : Rat) (c : Int) : evaluate s [(0,c)] = (c : Rat) := by
  simp [evaluate, Rat.zpow_zero, Rat.mul_one, Rat.add_zero]

private theorem traceDifference_evaluate (t : Rat) (ht : t ≠ 0) (n : Nat) :
    let s := t+t⁻¹
    (s+1)*evaluate s (traceDifference n) = tracePower t n - (traceAtMinusOne n : Rat) := by
  let s := t+t⁻¹
  have hs : s ≠ 0 := sum_nonzero t ht
  cases n with
  | zero =>
    simp [traceDifference, evaluate, tracePower, traceAtMinusOne]
    grind
  | succ n =>
    cases n with
    | zero =>
      simp [traceDifference, evaluate, tracePower_one, traceAtMinusOne]
      grind
    | succ n =>
      have first := traceDifference_evaluate t ht n
      have second := traceDifference_evaluate t ht (n+1)
      have step := tracePower_mul t ht (↑(n+1) : Int) 1
      rw [tracePower_one, show (↑(n+1) : Int)+1 = ↑(n+2) by omega,
        show (↑(n+1) : Int)-1 = ↑n by omega] at step
      have special : (traceAtMinusOne (n+2) : Rat) =
          -(traceAtMinusOne (n+1) : Rat)-(traceAtMinusOne n : Rat) := by
        rw [traceAtMinusOne_step, Rat.intCast_sub, Rat.intCast_neg]
      change (s+1)*evaluate s (traceDifference (n+2)) =
        tracePower t (↑(n+2) : Int) - (traceAtMinusOne (n+2) : Rat)
      rw [traceDifference, evaluate_addShift _ hs, evaluate_addShift _ hs, evaluate_constant]
      simp only [Rat.zpow_zero, Rat.zpow_one, Rat.mul_one, Rat.intCast_one, Rat.intCast_neg]
      change (s+1)*evaluate s (traceDifference n) = _ at first
      change (s+1)*evaluate s (traceDifference (n+1)) = _ at second
      change s*tracePower t (↑(n+1) : Int) = _ at step
      grind
termination_by n

private theorem evaluate_linear (s : Rat) (a b : Int) :
    evaluate s [(0,a),(1,b)] = (a : Rat)+(b : Rat)*s := by
  simp [evaluate, Rat.zpow_zero, Rat.zpow_one, Rat.mul_one, Rat.add_zero]

private theorem oddQuotientDifference_evaluate (t : Rat) (ht : t ≠ 0) (n : Nat) :
    let s := t+t⁻¹
    (s+1)*s*evaluate s (oddQuotientDifference n) =
      tracePower t (2*(n : Int)+1)-s*(oddQuotientAtMinusOne n : Rat) := by
  let s := t+t⁻¹
  have hs : s ≠ 0 := sum_nonzero t ht
  cases n with
  | zero =>
    change (s+1)*s*evaluate s [] = tracePower t 1-s*1
    rw [tracePower_one]
    change (s+1)*s*0 = s-s*1
    grind
  | succ n =>
    cases n with
    | zero =>
      have step := tracePower_mul t ht 2 1
      change tracePower t 1*tracePower t 2 = tracePower t 3+tracePower t 1 at step
      rw [tracePower_one, tracePower_two t ht] at step
      change s*(s*s-2) = tracePower t 3+s at step
      change (s+1)*s*evaluate s [(0,-1),(1,1)] = tracePower t 3-s*(-2)
      rw [evaluate_linear]
      simp only [Rat.intCast_one, Rat.intCast_neg]
      grind
    | succ n =>
      have first := oddQuotientDifference_evaluate t ht n
      have second := oddQuotientDifference_evaluate t ht (n+1)
      have step := tracePower_mul t ht (2*(↑(n+1) : Int)+1) 2
      rw [tracePower_two t ht,
        show 2*(↑(n+1) : Int)+1+2 = 2*(↑(n+2) : Int)+1 by omega,
        show 2*(↑(n+1) : Int)+1-2 = 2*(n : Int)+1 by omega] at step
      have special : (oddQuotientAtMinusOne (n+2) : Rat) =
          -(oddQuotientAtMinusOne (n+1) : Rat)-(oddQuotientAtMinusOne n : Rat) := by
        rw [oddQuotientAtMinusOne_step, Rat.intCast_sub, Rat.intCast_neg]
      have square : s^(2 : Int) = s*s := by
        rw [show (2 : Int) = 1+1 by decide, Rat.zpow_add hs, Rat.zpow_one]
      change (s+1)*s*evaluate s (oddQuotientDifference (n+2)) =
        tracePower t (2*(↑(n+2) : Int)+1)-s*(oddQuotientAtMinusOne (n+2) : Rat)
      rw [oddQuotientDifference, evaluate_addShift _ hs, evaluate_addShift _ hs,
        evaluate_addShift _ hs, evaluate_linear, square]
      simp only [Rat.zpow_zero, Rat.mul_one, Rat.intCast_neg, Rat.intCast_ofNat]
      change (s+1)*s*evaluate s (oddQuotientDifference n) = _ at first
      change (s+1)*s*evaluate s (oddQuotientDifference (n+1)) = _ at second
      change (s*s-2)*tracePower t (2*(↑(n+1) : Int)+1) = _ at step
      let a := evaluate s (oddQuotientDifference (n+1))
      let b := evaluate s (oddQuotientDifference n)
      let c := (oddQuotientAtMinusOne (n+1) : Rat)
      let d := (oddQuotientAtMinusOne n : Rat)
      change (s+1)*s*(-c+c*s+1*(s*s)*a+-2*a+-1*b) = _
      calc
        _ = (s*s-2)*((s+1)*s*a)-((s+1)*s*b)+(s+1)*s*(s-1)*c := by
          clear first second step special
          grind
        _ = (s*s-2)*tracePower t (2*(↑(n+1) : Int)+1)-tracePower t (2*(n : Int)+1)+s*(c+d) := by
          rw [show (s+1)*s*a = tracePower t (2*(↑(n+1) : Int)+1)-s*c from second,
            show (s+1)*s*b = tracePower t (2*(n : Int)+1)-s*d from first]
          clear first second step special
          grind
        _ = _ := by
          rw [step, special]
          grind
termination_by n

/-- The normalized Burau determinant polynomial in `s = t + t⁻¹` for
an absolute writhe of `2*n+1`. -/
def normalizedBurauPolynomial (n : Nat) : Polynomial :=
  addShift (addShift (traceDifference (n+1)) (traceDifference n) 0 1)
    (oddQuotientDifference n) 0 (-1)

private theorem normalizedBurauPolynomial_evaluate (t : Rat) (ht : t ≠ 0) (n : Nat) :
    let s := t+t⁻¹
    (s+1)*s*evaluate s (normalizedBurauPolynomial n) =
      s*(tracePower t (↑(n+1) : Int)+tracePower t n)-tracePower t (2*(n : Int)+1) := by
  let s := t+t⁻¹
  have hs : s ≠ 0 := sum_nonzero t ht
  have first := traceDifference_evaluate t ht n
  have second := traceDifference_evaluate t ht (n+1)
  have third := oddQuotientDifference_evaluate t ht n
  have sum : (traceAtMinusOne (n+1) : Rat)+(traceAtMinusOne n : Rat) =
      (oddQuotientAtMinusOne n : Rat) := by
    rw [← Rat.intCast_add, minusOne_sum]
  change (s+1)*s*evaluate s (normalizedBurauPolynomial n) = _
  rw [normalizedBurauPolynomial, evaluate_addShift _ hs, evaluate_addShift _ hs]
  simp only [Rat.zpow_zero, Rat.mul_one, Rat.intCast_one, Rat.intCast_neg]
  change (s+1)*evaluate s (traceDifference n) = _ at first
  change (s+1)*evaluate s (traceDifference (n+1)) = _ at second
  change (s+1)*s*evaluate s (oddQuotientDifference n) = _ at third
  grind

private theorem tracePower_absolute_writhe (t : Rat) (r : Int) (odd : r % 2 = 1) :
    let n := r.natAbs/2
    let k := (r+1)/2
    tracePower t r = tracePower t (2*(n : Int)+1) ∧
      tracePower t k+tracePower t (k-1) = tracePower t (↑(n+1) : Int)+tracePower t n := by
  let n := r.natAbs/2
  let k := (r+1)/2
  change tracePower t r = tracePower t (2*(n : Int)+1) ∧
      tracePower t k+tracePower t (k-1) = tracePower t (↑(n+1) : Int)+tracePower t n
  rcases Int.natAbs_eq r with positive | negative
  · have rForm : r = 2*(n : Int)+1 := by dsimp [n]; omega
    have kForm : k = (↑(n+1) : Int) := by dsimp [k]; omega
    have previous : k-1 = (n : Int) := by omega
    exact ⟨congrArg (tracePower t) rForm, by rw [previous,kForm]⟩
  · have rForm : r = -(2*(n : Int)+1) := by dsimp [n]; omega
    have kForm : k = -(n : Int) := by dsimp [k]; omega
    have previous : k-1 = -(↑(n+1) : Int) := by omega
    constructor
    · rw [rForm, tracePower_neg]
    · rw [previous,kForm,tracePower_neg,tracePower_neg,Rat.add_comm]

private theorem normalize_burau_equation (t : Rat) (ht : t ≠ 0) (r : Int) (odd : r % 2 = 1) :
    let s := t+t⁻¹
    let k := (r+1)/2
    let factor := (1+t)*(1+t*t)*t^((r-3)/2)
    s*(s*(s+2)*(1+t^r)-(1+t)*(t^(-k)+t^(r+k-1))) =
      factor*(s*(tracePower t k+tracePower t (k-1))-tracePower t r) := by
  let s := t+t⁻¹
  let k := (r+1)/2
  let factor := (1+t)*(1+t*t)*t^((r-3)/2)
  have multiply (a b c : Int) (eq : a+b = c) : t^a*t^b = t^c := by
    rw [← Rat.zpow_add ht, eq]
  have cancels : t*t⁻¹ = 1 := Rat.mul_inv_cancel _ ht
  have shift : factor = (1+t)*s*t^(k-1) := by
    have power : t*t^((r-3)/2) = t^(k-1) := by
      simpa only [Rat.zpow_one] using multiply 1 ((r-3)/2) (k-1) (by dsimp [k]; omega)
    have st : s*t = 1+t*t := by dsimp [s]; grind
    change (1+t)*(1+t*t)*t^((r-3)/2) = _
    rw [← power, ← st]
    grind
  have plus : s+2 = (1+t)*(1+t⁻¹) := by dsimp [s]; grind
  have pair : t^(k-1)*(tracePower t k+tracePower t (k-1)) = (1+t⁻¹)*(1+t^r) := by
    have along := multiply (k-1) k r (by dsimp [k]; omega)
    have small := multiply (k-1) (-k) (-1) (by omega)
    have near := multiply (k-1) (k-1) (r-1) (by dsimp [k]; omega)
    have previous := multiply r (-1) (r-1) (by omega)
    have unit := multiply (k-1) (-(k-1)) 0 (by omega)
    rw [Field.zpow_neg_one] at small previous
    rw [Rat.zpow_zero] at unit
    unfold tracePower
    grind
  have last : t^(k-1)*tracePower t r = t^(-k)+t^(r+k-1) := by
    have first := multiply (k-1) r (r+k-1) (by omega)
    have second := multiply (k-1) (-r) (-k) (by dsimp [k]; omega)
    unfold tracePower
    grind
  change s*(s*(s+2)*(1+t^r)-(1+t)*(t^(-k)+t^(r+k-1))) = _
  calc
    _ = s*(s*(1+t)*(1+t⁻¹)*(1+t^r)-(1+t)*(t^(-k)+t^(r+k-1))) := by
      rw [plus]
      grind
    _ = (1+t)*s*(s*(t^(k-1)*(tracePower t k+tracePower t (k-1)))-t^(k-1)*tracePower t r) := by
      rw [pair,last]
      grind
    _ = factor*(s*(tracePower t k+tracePower t (k-1))-tracePower t r) := by
      rw [shift]
      grind

/-- The normalized determinant of a four-strand unit-Jones knot is the
same explicit integer polynomial in `t+t⁻¹` at every regular rational
parameter. It depends only on the absolute writhe. -/
theorem unitJones_normalizedBurauPolynomial (t : Rat) (ht : t ≠ 0) (regular : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    standardBurauDeterminantOfOneSub t t⁻¹ w =
      (1+t)*(1+t*t)*t^((writhe w-3)/2)*
        evaluate (t+t⁻¹) (normalizedBurauPolynomial ((writhe w).natAbs/2)) := by
  let s := t+t⁻¹
  let r := writhe w
  let k := (r+1)/2
  let n := r.natAbs/2
  let factor := (1+t)*(1+t*t)*t^((r-3)/2)
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  rw [length_eq_crossingCounts] at parity
  have odd : r % 2 = 1 := by dsimp [r]; rw [writhe_eq_crossingCounts]; omega
  obtain ⟨full, half⟩ := tracePower_absolute_writhe t r odd
  change tracePower t r = tracePower t (2*(n : Int)+1) at full
  change tracePower t k+tracePower t (k-1) = tracePower t (↑(n+1) : Int)+tracePower t n at half
  have weighted := unitJones_burauDeterminant_odd_writhe t ht regular w knot unit
  have polynomial := normalizedBurauPolynomial_evaluate t ht n
  have normalize := normalize_burau_equation t ht r odd
  change (s+1)*standardBurauDeterminantOfOneSub t t⁻¹ w = _ at weighted
  change s*(s*(s+2)*(1+t^r)-(1+t)*(t^(-k)+t^(r+k-1))) =
    factor*(s*(tracePower t k+tracePower t (k-1))-tracePower t r) at normalize
  rw [half, full, ← polynomial] at normalize
  have hs : s ≠ 0 := sum_nonzero t ht
  have weight : s+1 ≠ 0 := sum_add_one_nonzero t ht
  change standardBurauDeterminantOfOneSub t t⁻¹ w = factor*evaluate s (normalizedBurauPolynomial n)
  have equality : (s+1)*s*standardBurauDeterminantOfOneSub t t⁻¹ w =
      (s+1)*s*(factor*evaluate s (normalizedBurauPolynomial n)) := by
    calc
      _ = s*((s+1)*standardBurauDeterminantOfOneSub t t⁻¹ w) := by grind
      _ = _ := by rw [weighted]; rw [normalize]; grind
  have product : (s+1)*s*(standardBurauDeterminantOfOneSub t t⁻¹ w-
      factor*evaluate s (normalizedBurauPolynomial n)) = 0 := by
    calc
      _ = (s+1)*s*standardBurauDeterminantOfOneSub t t⁻¹ w-
          (s+1)*s*(factor*evaluate s (normalizedBurauPolynomial n)) := by grind
      _ = 0 := by rw [equality, Rat.sub_self]
  have nonzero : (s+1)*s ≠ 0 := fun h => (Rat.mul_eq_zero.mp h).elim weight hs
  exact AddCommGroup.sub_eq_zero_iff.mp ((Rat.mul_eq_zero.mp product).resolve_left nonzero)

private theorem traceDifference_supported (n : Nat) :
    SupportedIn (traceDifference n) 0 ((n : Int)-1) := by
  intro e outside
  cases n with
  | zero => simp [traceDifference, coefficient]
  | succ n =>
    cases n with
    | zero => simp [traceDifference, coefficient, show e ≠ 0 by omega]
    | succ n =>
      have first := traceDifference_supported (n+1) (e-1) (by omega)
      have second := traceDifference_supported n e (by omega)
      rw [traceDifference, coefficient_addShift, coefficient_addShift, Int.sub_zero,
        first, second]
      simp [coefficient, show e ≠ 0 by omega]
termination_by n

private theorem oddQuotientDifference_supported (n : Nat) :
    SupportedIn (oddQuotientDifference n) 0 (2*(n : Int)-1) := by
  intro e outside
  cases n with
  | zero => simp [oddQuotientDifference, coefficient]
  | succ n =>
    cases n with
    | zero => simp [oddQuotientDifference, coefficient, show e ≠ 0 by omega, show e ≠ 1 by omega]
    | succ n =>
      have shifted := oddQuotientDifference_supported (n+1) (e-2) (by omega)
      have previous := oddQuotientDifference_supported (n+1) e (by omega)
      have earlier := oddQuotientDifference_supported n e (by omega)
      rw [oddQuotientDifference, coefficient_addShift, coefficient_addShift, coefficient_addShift]
      simp only [Int.sub_zero, shifted, previous, earlier]
      simp [coefficient, show e ≠ 0 by omega, show e ≠ 1 by omega]
termination_by n

private theorem oddQuotientDifference_lead (n : Nat) :
    coefficient (oddQuotientDifference (n+1)) (2*(↑(n+1) : Int)-1) = 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let e := 2*(↑(n+2) : Int)-1
    have previous := oddQuotientDifference_supported (n+1) e (.inr (by dsimp [e]; omega))
    have earlier := oddQuotientDifference_supported n e (.inr (by dsimp [e]; omega))
    change coefficient (oddQuotientDifference (n+2)) e = 1
    rw [oddQuotientDifference, coefficient_addShift, coefficient_addShift, coefficient_addShift,
      show e-2 = 2*(↑(n+1) : Int)-1 by dsimp [e]; omega, ih]
    simp only [Int.sub_zero, previous, earlier]
    simp [coefficient, show e ≠ 0 by dsimp [e]; omega, show e ≠ 1 by dsimp [e]; omega]

/-- For absolute writhe at least five, the normalized polynomial in
`s = t + t⁻¹` has degree two less than that writhe. -/
theorem normalizedBurauPolynomial_degree (n : Nat) (large : 2 ≤ n) :
    SupportedIn (normalizedBurauPolynomial n) 0 (2*(n : Int)-1) ∧
      coefficient (normalizedBurauPolynomial n) (2*(n : Int)-1) = -1 := by
  constructor
  · intro e outside
    have first := traceDifference_supported (n+1) e (by omega)
    have second := traceDifference_supported n e (by omega)
    have third := oddQuotientDifference_supported n e outside
    rw [normalizedBurauPolynomial, coefficient_addShift, coefficient_addShift]
    simp [first, second, third]
  · let e := 2*(n : Int)-1
    have first := traceDifference_supported (n+1) e (.inr (by dsimp [e]; omega))
    have second := traceDifference_supported n e (.inr (by dsimp [e]; omega))
    have third : coefficient (oddQuotientDifference n) e = 1 := by
      cases n with
      | zero => omega
      | succ n => exact oddQuotientDifference_lead n
    change coefficient (normalizedBurauPolynomial n) e = -1
    rw [normalizedBurauPolynomial, coefficient_addShift, coefficient_addShift]
    simp [first, second, third]

/-- At absolute writhe one and three the normalized polynomial is one. -/
theorem normalizedBurauPolynomial_small :
    normalizedBurauPolynomial 0 = [(0,1)] ∧ normalizedBurauPolynomial 1 = [(0,1)] := by
  decide +kernel

/-- The first nonconstant normalized polynomial, at absolute writhe five. -/
theorem normalizedBurauPolynomial_writhe_five :
    normalizedBurauPolynomial 2 = [(0,-7),(1,4),(2,2),(3,-1)] := by
  decide +kernel

private def symmetricPower : Nat → Polynomial
  | 0 => [(0,1)]
  | n+1 => addShift (addShift [] (symmetricPower n) 1 1) (symmetricPower n) (-1) 1

private theorem symmetricPower_evaluate (t : Rat) (ht : t ≠ 0) (n : Nat) :
    evaluate t (symmetricPower n) = (t+t⁻¹)^n := by
  induction n with
  | zero => simp [symmetricPower, evaluate_constant, Rat.pow_zero]
  | succ n ih =>
    rw [symmetricPower, evaluate_addShift _ ht, evaluate_addShift _ ht, ih, Rat.pow_succ,
      Rat.zpow_one, Field.zpow_neg_one]
    change 0+(1 : Rat)*t*(t+t⁻¹)^n+1*t⁻¹*(t+t⁻¹)^n = _
    grind

private theorem symmetricPower_supported (n : Nat) :
    SupportedIn (symmetricPower n) (-(n : Int)) n := by
  intro e outside
  induction n generalizing e with
  | zero => simp [symmetricPower, coefficient, show e ≠ 0 by omega]
  | succ n ih =>
    have left := ih (e-1) (by omega)
    have right := ih (e-(-1)) (by omega)
    rw [symmetricPower, coefficient_addShift, coefficient_addShift, left, right]
    simp [coefficient]

private theorem symmetricPower_edges (n : Nat) :
    coefficient (symmetricPower n) n = 1 ∧ coefficient (symmetricPower n) (-(n : Int)) = 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have above := symmetricPower_supported n ((n : Int)+2) (.inr (by omega))
    have below := symmetricPower_supported n (-(n : Int)-2) (.inl (by omega))
    constructor
    · rw [symmetricPower, coefficient_addShift, coefficient_addShift,
        show (↑(n+1) : Int)-1 = ↑n by omega, show (↑(n+1) : Int)-(-1) = ↑n+2 by omega,
        ih.1, above]
      simp [coefficient]
    · rw [symmetricPower, coefficient_addShift, coefficient_addShift,
        show -(↑(n+1) : Int)-1 = -(n : Int)-2 by omega,
        show -(↑(n+1) : Int)-(-1) = -(n : Int) by omega, below, ih.2]
      simp [coefficient]

private def coefficientWindow (p : Polynomial) (n : Nat) : Polynomial :=
  (List.range (n+1)).map fun (i : Nat) => ((i : Int),coefficient p (i : Int))

private theorem coefficientWindow_append (p : Polynomial) (n : Nat) :
    coefficientWindow p (n+1) = coefficientWindow p n ++ [((↑(n+1) : Int),coefficient p (↑(n+1) : Int))] := by
  unfold coefficientWindow
  rw [List.range_succ (n := n+1), List.map_append]
  rfl

private theorem coefficientWindow_coefficient (p : Polynomial) (n : Nat) (e : Int) :
    coefficient (coefficientWindow p n) e = if 0 ≤ e ∧ e ≤ n then coefficient p e else 0 := by
  induction n with
  | zero =>
    change coefficient [(0,coefficient p 0)] e = if 0 ≤ e ∧ e ≤ 0 then coefficient p e else 0
    by_cases zero : e = 0
    · subst e; simp [coefficient]
    · have outside : ¬ (0 ≤ e ∧ e ≤ 0) := by omega
      simp [zero, outside, coefficient]
  | succ n ih =>
    rw [coefficientWindow_append]
    have split : coefficient (coefficientWindow p n ++ [((↑(n+1) : Int),coefficient p (↑(n+1) : Int))]) e =
        coefficient (coefficientWindow p n) e + (if e = ↑(n+1) then coefficient p (↑(n+1)) else 0) := by
      simp [coefficient, List.map_append]
    rw [split, ih]
    by_cases endpoint : e = ↑(n+1)
    · subst e
      have old : ¬ (0 ≤ (↑(n+1) : Int) ∧ (↑(n+1) : Int) ≤ ↑n) := by omega
      have current : 0 ≤ (↑(n+1) : Int) ∧ (↑(n+1) : Int) ≤ ↑(n+1) := by omega
      simp only [ite_eq_right old, ite_eq_left current, ite_true, Int.zero_add]
    · have same : (0 ≤ e ∧ e ≤ ↑(n+1)) ↔ (0 ≤ e ∧ e ≤ ↑n) := by omega
      simp only [ite_eq_right endpoint, Int.add_zero, same]

private def expandSymmetric (p : Polynomial) : Nat → Polynomial
  | 0 => [(0,coefficient p 0)]
  | n+1 => addShift (expandSymmetric p n) (symmetricPower (n+1)) 0 (coefficient p (↑(n+1)))

private theorem expandSymmetric_evaluate (t : Rat) (ht : t ≠ 0) (p : Polynomial) (n : Nat) :
    evaluate t (expandSymmetric p n) = evaluate (t+t⁻¹) (coefficientWindow p n) := by
  induction n with
  | zero =>
    change evaluate t [(0,coefficient p 0)] = evaluate (t+t⁻¹) [(0,coefficient p 0)]
    rw [evaluate_constant, evaluate_constant]
  | succ n ih =>
    rw [expandSymmetric, evaluate_addShift _ ht, Rat.zpow_zero, Rat.mul_one, ih,
      symmetricPower_evaluate t ht, coefficientWindow_append]
    simp only [evaluate, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Rat.add_zero, Rat.zpow_natCast]

private theorem expandSymmetric_supported (p : Polynomial) (n : Nat) :
    SupportedIn (expandSymmetric p n) (-(n : Int)) n := by
  intro e outside
  induction n generalizing e with
  | zero => simp [expandSymmetric, coefficient, show e ≠ 0 by omega]
  | succ n ih =>
    have previous := ih e (by omega)
    have last := symmetricPower_supported (n+1) e outside
    rw [expandSymmetric, coefficient_addShift, Int.sub_zero, previous, last]
    omega

private theorem expandSymmetric_edges (p : Polynomial) (n : Nat) :
    coefficient (expandSymmetric p n) n = coefficient p n ∧
      coefficient (expandSymmetric p n) (-(n : Int)) = coefficient p n := by
  cases n with
  | zero => simp [expandSymmetric, coefficient]
  | succ n =>
    obtain ⟨upper,lower⟩ := symmetricPower_edges (n+1)
    have atTop := expandSymmetric_supported p n (↑(n+1)) (.inr (by omega))
    have atBottom := expandSymmetric_supported p n (-(↑(n+1) : Int)) (.inl (by omega))
    constructor
    · rw [expandSymmetric, coefficient_addShift, Int.sub_zero, atTop, upper]
      omega
    · rw [expandSymmetric, coefficient_addShift, Int.sub_zero, atBottom, lower]
      omega

/-- The normalized determinant as a symmetric Laurent polynomial in the
original Burau parameter. The absolute writhe is `2*n+1`. -/
def normalizedBurauLaurent (n : Nat) : Polynomial :=
  expandSymmetric (normalizedBurauPolynomial n) (2*n-1)

private theorem normalizedBurauPolynomial_support (n : Nat) :
    SupportedIn (normalizedBurauPolynomial n) 0 ((2*n-1 : Nat) : Int) := by
  by_cases large : 2 ≤ n
  · intro e outside
    exact (normalizedBurauPolynomial_degree n large).1 e (by omega)
  · have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl
    · rw [normalizedBurauPolynomial_small.1]
      intro e outside
      simp [coefficient, show e ≠ 0 by omega]
    · rw [normalizedBurauPolynomial_small.2]
      intro e outside
      simp [coefficient, show e ≠ 0 by omega]

/-- The two extreme coefficients occur at `±(2*n-1)`, and both are `-1`
when the absolute writhe is at least five. -/
theorem normalizedBurauLaurent_extremes (n : Nat) (large : 2 ≤ n) :
    SupportedIn (normalizedBurauLaurent n) (-(2*(n : Int)-1)) (2*(n : Int)-1) ∧
      coefficient (normalizedBurauLaurent n) (-(2*(n : Int)-1)) = -1 ∧
      coefficient (normalizedBurauLaurent n) (2*(n : Int)-1) = -1 := by
  have cast : ((2*n-1 : Nat) : Int) = 2*(n : Int)-1 := by omega
  obtain ⟨above,below⟩ := expandSymmetric_edges (normalizedBurauPolynomial n) (2*n-1)
  have support := expandSymmetric_supported (normalizedBurauPolynomial n) (2*n-1)
  unfold normalizedBurauLaurent
  rw [cast] at above below support
  exact ⟨support, below.trans (normalizedBurauPolynomial_degree n large).2,
    above.trans (normalizedBurauPolynomial_degree n large).2⟩

private theorem normalizedBurauLaurent_evaluate (t : Rat) (ht : t ≠ 0) (n : Nat) :
    evaluate t (normalizedBurauLaurent n) = evaluate (t+t⁻¹) (normalizedBurauPolynomial n) := by
  have cover (e : Int) : coefficient (coefficientWindow (normalizedBurauPolynomial n) (2*n-1)) e =
      coefficient (normalizedBurauPolynomial n) e := by
    rw [coefficientWindow_coefficient]
    split
    · rfl
    · rw [normalizedBurauPolynomial_support n e (by omega)]
  rw [normalizedBurauLaurent, expandSymmetric_evaluate t ht, evaluate_congr _ cover]

/-- At the Fox coloring parameter, every writhe polynomial evaluates to one. -/
theorem normalizedBurauLaurent_atMinusOne (n : Nat) : evaluate (-1) (normalizedBurauLaurent n) = 1 := by
  have nonzero : (-1 : Rat) ≠ 0 := by decide
  have sum : (-1 : Rat)+(-1 : Rat)⁻¹ = -2 := by decide +kernel
  have inv : (-1 : Rat)⁻¹ = -1 := by decide +kernel
  have adjacent (r : Int) : tracePower (-1) (r+1) = -tracePower (-1) r := by
    unfold tracePower
    rw [show -(r+1) = -r+(-1) by omega, Rat.zpow_add nonzero, Rat.zpow_add nonzero,
      Rat.zpow_one, Field.zpow_neg_one, inv]
    grind
  have oddPower (r : Int) : (-1 : Rat)^(2*r+1) = -1 := by
    rw [Rat.zpow_add nonzero, minusOne_evenExponent, Rat.zpow_one, Rat.one_mul]
  have negativeOddPower (r : Int) : (-1 : Rat)^(-(2*r+1)) = -1 := by
    rw [Rat.zpow_neg, oddPower, inv]
  have oddTrace : tracePower (-1) (2*(n : Int)+1) = -2 := by
    rw [tracePower, oddPower, negativeOddPower]
    decide +kernel
  have h := normalizedBurauPolynomial_evaluate (-1) nonzero n
  dsimp only at h
  rw [sum, show (↑(n+1) : Int) = (n : Int)+1 by omega, adjacent, oddTrace] at h
  rw [normalizedBurauLaurent_evaluate (-1) nonzero, sum]
  grind

/-- The Laurent polynomial specializes to the same normalized determinant
at every regular nonzero rational parameter. -/
theorem unitJones_normalizedBurauLaurent (t : Rat) (ht : t ≠ 0) (regular : t ≠ -1)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    standardBurauDeterminantOfOneSub t t⁻¹ w =
      (1+t)*(1+t*t)*t^((writhe w-3)/2)*
        evaluate t (normalizedBurauLaurent ((writhe w).natAbs/2)) := by
  rw [normalizedBurauLaurent_evaluate t ht]
  exact unitJones_normalizedBurauPolynomial t ht regular w knot unit

/-- The two small absolute writhes give the constant Laurent polynomial. -/
theorem normalizedBurauLaurent_small :
    normalizedBurauLaurent 0 = [(0,1)] ∧ normalizedBurauLaurent 1 = [(0,1)] := by
  decide +kernel

/-- The exact Laurent coefficients at absolute writhe five. -/
theorem normalizedBurauLaurent_writhe_five :
    normalizedBurauLaurent 2 = [(-3,-1),(-2,2),(-1,1),(0,-3),(1,1),(2,2),(3,-1)] := by
  decide +kernel

end Jones.TL₄
