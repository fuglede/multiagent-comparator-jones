import Proofs.FourStrandProperPowers
import Proofs.FourStrandCentralTwists

/-!
# Congruences for signed full twists of four-strand powers

The two derivative conditions at one and minus one together constrain
the signed twist, the writhe, and the folded trace modulo the power
exponent. A folded trace obstruction applies to an explicit infinite
family.
-/

namespace Jones.TL₄

private def minusOneSign (n : Int) : Int := if n % 2 = 0 then 1 else -1

private theorem trace_writhe_residues_of_aligned_twist (w : BraidWord 3) (m : Int) (n : Nat)
    (positive : 0 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (align : (n : Int) ∣ 4*m-minusOneSign (-((writhe (List.replicate n w).flatten+1)/2))) :
    let power := (List.replicate n w).flatten
    let sign := minusOneSign (-((writhe power+1)/2))
    (n : Int) ∣ foldedTraceAtMinusOneInt power ∧ (n : Int) ∣ writhe (addSignedFullTwists m power)-3*sign := by
  let power := (List.replicate n w).flatten
  let tau := foldedTraceAtMinusOneInt power
  let sign := minusOneSign (-((writhe power+1)/2))
  change (n : Int) ∣ 4*m-sign at align
  have signSquare : sign*sign = 1 := by
    unfold sign minusOneSign
    split <;> decide
  have first : (n : Int) ∣ sign-2*m*(2-tau) :=
    unitJones_signedFullTwist_power_congruence w m n positive knot unit
  have depA := Int.dvd_trans first (Int.dvd_mul_left 2 (sign-2*m*(2-tau)))
  have depB := Int.dvd_trans align (Int.dvd_mul_right (4*m-sign) (2-tau))
  have dep := Int.dvd_add depA depB
  rw [show 2*(sign-2*m*(2-tau))+(4*m-sign)*(2-tau) = sign*tau by grind] at dep
  have trace := Int.dvd_trans dep (Int.dvd_mul_left sign (sign*tau))
  rw [← Int.mul_assoc, signSquare, Int.one_mul] at trace
  have writheMove := Int.dvd_trans align (Int.dvd_mul_left 3 (4*m-sign))
  have writheSum := Int.dvd_add (Int.dvd_mul_right (n : Int) (writhe w)) writheMove
  have writheMod : (n : Int) ∣ writhe (addSignedFullTwists m power)-3*sign := by
    change (n : Int) ∣ writhe (addSignedFullTwists m (List.replicate n w).flatten)-3*sign
    rw [writhe_signedFullTwist_replicate,
      show (n : Int)*writhe w+12*m-3*sign = (n : Int)*writhe w+3*(4*m-sign) by grind]
    exact writheSum
  exact ⟨trace, writheMod⟩

private theorem dvd_cancel_coprime_factor {n d x : Int} (coprime : Int.gcd n d = 1)
    (divides : n ∣ d*x) : n ∣ x := by
  have reduced := Int.dvd_gcd_mul_iff_dvd_mul.mpr divides
  simpa only [coprime, Int.natCast_one, Int.one_mul] using reduced

private theorem dvd_of_twist_cubic_and_square (n u : Int)
    (three : Int.gcd n 3 = 1 ∨ (27 : Int) ∣ n)
    (five : Int.gcd n 5 = 1 ∨ (25 : Int) ∣ n)
    (square : n ∣ 15*((4*u)^2-1))
    (cubic : n ∣ (4*u-1)*(6*u^2-4*u-1)) :
    n ∣ 4*u-1 := by
  let y := 4*u-1
  let q := 6*u^2-4*u-1
  let factor3 : Int := if Int.gcd n 3 = 1 then 1 else 9
  let factor5 : Int := if Int.gcd n 5 = 1 then 1 else 5
  have scaledCube := Int.dvd_trans cubic (Int.dvd_mul_left 120 ((4*u-1)*(6*u^2-4*u-1)))
  have scaledSquare := Int.dvd_trans square (Int.dvd_mul_left (3*(4*u)-11) (15*((4*u)^2-1)))
  have scaled := Int.dvd_sub scaledCube scaledSquare
  rw [show 120*((4*u-1)*(6*u^2-4*u-1)) -
    (3*(4*u)-11)*(15*((4*u)^2-1)) = 45*y by dsimp only [y]; grind] at scaled
  have remove3 : n ∣ factor3*(5*y) := by
    by_cases h : Int.gcd n 3 = 1
    · simp only [factor3, h, ↓reduceIte, Int.one_mul]
      rw [show 45*y = 3*(3*(5*y)) by grind] at scaled
      exact dvd_cancel_coprime_factor h (dvd_cancel_coprime_factor h scaled)
    · simpa only [factor3, h, ↓reduceIte, ← Int.mul_assoc, show (9 : Int)*5 = 45 by decide] using scaled
  have reduced : n ∣ (factor3*factor5)*y := by
    by_cases h : Int.gcd n 5 = 1
    · simp only [factor5, h, ↓reduceIte, Int.mul_one]
      rw [show factor3*(5*y) = 5*(factor3*y) by grind] at remove3
      exact dvd_cancel_coprime_factor h remove3
    · simpa only [factor5, h, ↓reduceIte, Int.mul_assoc] using remove3
  have factor3Divides : factor3 ∣ q^3-1 := by
    by_cases h : Int.gcd n 3 = 1
    · simp [factor3, h]
    · have h27 := three.resolve_left h
      have hy : (3 : Int) ∣ y := by
        have d := Int.dvd_trans h27 scaled
        rw [show 45*y = 9*(5*y) by grind] at d
        exact dvd_cancel_coprime_factor (by decide : Int.gcd 3 5 = 1)
          (Int.dvd_of_mul_dvd_mul_left (by decide : (9 : Int) ≠ 0) d)
      have hq : (3 : Int) ∣ q-1 := by
        rw [show q-1 = 3*(2*u^2-1)-y by dsimp only [q,y]; grind]
        exact Int.dvd_sub (Int.dvd_mul_right ..) hy
      obtain ⟨k, kEq⟩ := hq
      have qEq : q = 3*k+1 := by omega
      simp only [factor3, h, ↓reduceIte]
      refine ⟨k+3*k^2+3*k^3, ?_⟩
      rw [qEq]
      grind
  have factor5Divides : factor5 ∣ q^3+1 := by
    by_cases h : Int.gcd n 5 = 1
    · simp [factor5, h]
    · have h25 := five.resolve_left h
      have hy : (5 : Int) ∣ y := by
        have d := Int.dvd_trans h25 scaled
        rw [show 45*y = 5*(9*y) by grind] at d
        exact dvd_cancel_coprime_factor (by decide : Int.gcd 5 9 = 1)
          (Int.dvd_of_mul_dvd_mul_left (by decide : (5 : Int) ≠ 0) d)
      have h3u : (5 : Int) ∣ 3*u-2 := by
        rw [show 3*u-2 = 2*y-5*u by dsimp only [y]; grind]
        exact Int.dvd_sub (Int.dvd_trans hy (Int.dvd_mul_left ..)) (Int.dvd_mul_right ..)
      have hq : (5 : Int) ∣ q+1 := by
        rw [show q+1 = (2*u)*(3*u-2) by dsimp only [q]; grind]
        exact Int.dvd_trans h3u (Int.dvd_mul_left ..)
      simp only [factor5, h, ↓reduceIte]
      rw [show q^3+1 = (q+1)*(q^2-q+1) by grind]
      exact Int.dvd_trans hq (Int.dvd_mul_right ..)
  have both : (factor3*factor5) ∣ q^6-1 := by
    rw [show q^6-1 = (q^3-1)*(q^3+1) by grind]
    exact Int.mul_dvd_mul factor3Divides factor5Divides
  obtain ⟨coeff, coeffEq⟩ := both
  have less : n ∣ (q^6-1)*y := by
    rw [coeffEq, show ((factor3*factor5)*coeff)*y = ((factor3*factor5)*y)*coeff by grind]
    exact Int.dvd_trans reduced (Int.dvd_mul_right ..)
  have more : n ∣ q^6*y := by
    rw [show q^6*y = q^5*(y*q) by grind]
    exact Int.dvd_trans cubic (Int.dvd_mul_left ..)
  have goal := Int.dvd_sub more less
  rwa [show q^6*y-(q^6-1)*y = y by grind] at goal

/-- The signed twist and the writhe must match the same unknot sign
modulo the exponent, and the folded trace of the untwisted power must
vanish. This applies when the exponent is coprime to three or divisible
by twenty-seven, and coprime to five or divisible by twenty-five. -/
theorem signedFullTwist_power_residues_of_unitJones_of_exponent (w : BraidWord 3)
    (m : Int) (n : Nat) (positive : 0 < n)
    (three : Int.gcd (n : Int) 3 = 1 ∨ (27 : Int) ∣ (n : Int))
    (five : Int.gcd (n : Int) 5 = 1 ∨ (25 : Int) ∣ (n : Int))
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    (n : Int) ∣ 4*m-sign ∧ (n : Int) ∣ foldedTraceAtMinusOneInt power ∧
      (n : Int) ∣ writhe (addSignedFullTwists m power)-3*sign := by
  let power := (List.replicate n w).flatten
  let sign := minusOneSign (-((writhe power+1)/2))
  let u := sign*m
  have signSquare : sign*sign = 1 := by
    unfold sign minusOneSign
    split <;> decide
  have atOne := dvd_signedFullTwistIndex_of_unitJones_power w m n knot unit
  have square : (n : Int) ∣ 15*((4*u)^2-1) := by
    rw [show (4*u)^2-1 = (4*m)^2-1 by change (4*(sign*m))^2-1 = _; grind]
    exact atOne
  have cubic : (n : Int) ∣ (4*u-1)*(6*u^2-4*u-1) :=
    dvd_signedFullTwistIndex_of_unitJones_power_reflected w m n positive knot unit
  have xOne := dvd_of_twist_cubic_and_square (n : Int) u three five square cubic
  have twist := Int.dvd_trans xOne (Int.dvd_mul_left sign (4*u-1))
  rw [show sign*(4*u-1) = 4*m-sign by change sign*(4*(sign*m)-1) = _; grind] at twist
  exact ⟨twist, trace_writhe_residues_of_aligned_twist w m n positive knot unit twist⟩

/-- For exponents coprime to fifteen, the signed twist and the writhe
must match the same unknot sign modulo the exponent, and the folded
trace of the untwisted power must vanish modulo the exponent. -/
theorem signedFullTwist_power_residues_of_unitJones (w : BraidWord 3) (m : Int) (n : Nat)
    (positive : 0 < n) (coprime : Int.gcd (n : Int) 15 = 1)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    (n : Int) ∣ 4*m-sign ∧ (n : Int) ∣ foldedTraceAtMinusOneInt power ∧
      (n : Int) ∣ writhe (addSignedFullTwists m power)-3*sign := by
  have gcdFactor (d : Int) (divides : d ∣ 15) : Int.gcd (n : Int) d = 1 := by
    have h := Int.dvd_gcd (Int.gcd_dvd_left (n : Int) d)
      (Int.dvd_trans (Int.gcd_dvd_right (n : Int) d) divides)
    rw [coprime] at h
    exact Nat.eq_one_of_dvd_one h
  exact signedFullTwist_power_residues_of_unitJones_of_exponent w m n positive
    (.inl (gcdFactor 3 (by decide))) (.inl (gcdFactor 5 (by decide))) knot unit

/-- At small writhe, a twisted power with exponent greater than six and
coprime to fifteen can have unit Jones only at writhe three or minus three. -/
theorem writhe_eq_three_or_neg_three_of_unitJones_signedPower (w : BraidWord 3) (m : Int) (n : Nat)
    (large : 6 < n) (coprime : Int.gcd (n : Int) 15 = 1)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (lower : -3 ≤ writhe (addSignedFullTwists m (List.replicate n w).flatten))
    (upper : writhe (addSignedFullTwists m (List.replicate n w).flatten) ≤ 3) :
    let e := writhe (addSignedFullTwists m (List.replicate n w).flatten)
    e = 3 ∨ e = -3 := by
  let power := (List.replicate n w).flatten
  let e := writhe (addSignedFullTwists m power)
  let sign := minusOneSign (-((writhe power+1)/2))
  change -3 ≤ e at lower
  change e ≤ 3 at upper
  have congruence : (n : Int) ∣ e-3*sign :=
    (signedFullTwist_power_residues_of_unitJones w m n (by omega) coprime knot unit).2.2
  have signs : sign = 1 ∨ sign = -1 := by
    unfold sign minusOneSign
    split <;> simp
  have small : (e-3*sign).natAbs < (n : Int).natAbs := by
    rcases signs with h | h <;> rw [h] <;> omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs congruence small
  change e = 3 ∨ e = -3
  rcases signs with h | h <;> rw [h] at zero <;> omega


private theorem foldedTrace_power_not_dvd_of_traceSquare_sub_two_dvd_seven (w : BraidWord 3)
    (traceSquare : (7 : Int) ∣ (foldedTraceAtMinusOneInt w)^2-2) (n : Nat) (odd : n % 2 = 1) :
    ¬ (7 : Int) ∣ foldedTraceAtMinusOneInt (List.replicate n w).flatten := by
  let T (j : Nat) := foldedTraceAtMinusOneInt (List.replicate (j+1) w).flatten
  let s := foldedTraceAtMinusOneInt w
  have T0 : T 0 = s := by simp [T, s]
  have secondOrder := foldedTraceAtMinusOneInt_replicate_second_order w
  change T 1 = (T 0)^2-2 ∧ ∀ j, T (j+2) = T 0*T (j+1)-T j at secondOrder
  rw [T0] at secondOrder
  obtain ⟨T1, recur⟩ := secondOrder
  have recurTwo (j : Nat) : T (j+4) = (s^2-2)*T (j+2)-T j := by
    have r0 := recur j
    have r1 := recur (j+1)
    have r2 := recur (j+2)
    have step : T (j+3) = s*T (j+2)-T (j+1) := r1
    rw [show j+2+2 = j+4 by omega, show j+2+1 = j+3 by omega, step] at r2
    have cancel : s*T (j+1) = T (j+2)+T j := by rw [r0]; grind
    calc
      T (j+4) = s*(s*T (j+2)-T (j+1))-T (j+2) := r2
      _ = (s^2-1)*T (j+2)-s*T (j+1) := by grind
      _ = _ := by rw [cancel]; grind
  have base : ¬ (7 : Int) ∣ s := by
    intro h
    have d := Int.dvd_trans h (Int.dvd_mul_right s s)
    have impossible := Int.dvd_sub d traceSquare
    rw [show s*s-(s^2-2) = 2 by grind] at impossible
    exact (by decide : ¬ (7 : Int) ∣ 2) impossible
  have all (j : Nat) : (¬ (7 : Int) ∣ T (2*j)) ∧ (¬ (7 : Int) ∣ T (2*j+2)) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, T0, recur 0, T1, T0]
      refine ⟨base, fun h => ?_⟩
      have v := Int.dvd_trans traceSquare (Int.dvd_mul_left s (s^2-2))
      exact base (by simpa only [Int.sub_sub_self] using Int.dvd_sub v h)
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+2 by omega, show 2*j+2+2 = 2*j+4 by omega, recurTwo]
      refine ⟨ih.2, fun h => ?_⟩
      have v := Int.dvd_trans traceSquare (Int.dvd_mul_right (s^2-2) (T (2*j+2)))
      exact ih.1 (by simpa only [Int.sub_sub_self] using Int.dvd_sub v h)
  have nEq : n = 2*(n/2)+1 := by omega
  have value : foldedTraceAtMinusOneInt (List.replicate n w).flatten = T (2*(n/2)) :=
    congrArg (fun count => foldedTraceAtMinusOneInt (List.replicate count w).flatten) nEq
  rw [value]
  exact (all (n/2)).1

/-- At every odd exponent divisible by seven in the stated arithmetic
range, a seed whose folded trace squares to two modulo seven is
excluded at every signed full-twist index. -/
theorem not_unitJones_of_signedFullTwist_power_of_foldedTrace_square_mod_seven (w : BraidWord 3)
    (m : Int) (n : Nat) (odd : n % 2 = 1) (multiple : (7 : Int) ∣ (n : Int))
    (three : Int.gcd (n : Int) 3 = 1 ∨ (27 : Int) ∣ (n : Int))
    (five : Int.gcd (n : Int) 5 = 1 ∨ (25 : Int) ∣ (n : Int))
    (traceSquare : (7 : Int) ∣ (foldedTraceAtMinusOneInt w)^2-2)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩) :
    jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have trace := (signedFullTwist_power_residues_of_unitJones_of_exponent w m n (by omega) three five knot unit).2.1
  exact foldedTrace_power_not_dvd_of_traceSquare_sub_two_dvd_seven w traceSquare n odd
    (Int.dvd_trans multiple trace)


/-- The four-strand word sigma-one, inverse sigma-two, sigma-three. -/
def negativeMiddleRotation : BraidWord 3 := [⟨0,.positive⟩, ⟨1,.negative⟩, ⟨2,.positive⟩]

/-- Every signed full twist of an odd power of the negative-middle
rotation in the stated exponent range is a knot with nonunit Jones. -/
theorem negativeMiddleRotation_signedFullTwist_power_nonunit (m : Int) (n : Nat)
    (odd : n % 2 = 1) (multiple : (7 : Int) ∣ (n : Int))
    (three : Int.gcd (n : Int) 3 = 1 ∨ (27 : Int) ∣ (n : Int))
    (five : Int.gcd (n : Int) 5 = 1 ∨ (25 : Int) ∣ (n : Int)) :
    let b : Braid := ⟨3, addSignedFullTwists m (List.replicate n negativeMiddleRotation).flatten⟩
    IsKnot b ∧ jonesCoefficient b ≠ oneCoefficient := by
  have indices : ((List.replicate n negativeMiddleRotation).flatten.map Crossing.index) =
      ((List.replicate n mixedRotationWord).flatten.map Crossing.index) := by
    clear odd multiple three five
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.replicate_succ,
        List.flatten_cons, List.map_append, ih]
      rfl
  have knot : IsKnot ⟨3, (List.replicate n negativeMiddleRotation).flatten⟩ := by
    have large : 7 ≤ (n : Int) := Int.le_of_dvd (by omega) multiple
    have haveKnot := (mixedRotationPower_signedFullTwist_nonunit 0 n odd (by omega)).1
    change IsKnot ⟨3, (List.replicate n mixedRotationWord).flatten⟩ at haveKnot
    unfold IsKnot at haveKnot ⊢
    rw [ClosurePermutation.componentCount_eq_cycleCount] at haveKnot ⊢
    rwa [indices]
  have twistKnot := (addSignedFullTwists_isKnot_iff m _).mpr knot
  have seed : (7 : Int) ∣ (foldedTraceAtMinusOneInt negativeMiddleRotation)^2-2 := by decide +kernel
  exact ⟨twistKnot, not_unitJones_of_signedFullTwist_power_of_foldedTrace_square_mod_seven
    negativeMiddleRotation m n odd multiple three five seed twistKnot⟩

section LaurentCoefficients

open SparseLaurent Lean.Grind

private theorem aligned_twist_of_divisor_in_range (w : BraidWord 3) (m : Int) (n d : Nat)
    (positive : 0 < n) (factor : d ∣ n)
    (three : Int.gcd (d : Int) 3 = 1 ∨ (27 : Int) ∣ (d : Int))
    (five : Int.gcd (d : Int) 5 = 1 ∨ (25 : Int) ∣ (d : Int))
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign := minusOneSign (-((writhe power+1)/2))
    (d : Int) ∣ 4*m-sign := by
  let power := (List.replicate n w).flatten
  let sign := minusOneSign (-((writhe power+1)/2))
  let u := sign*m
  have squareSign : sign*sign = 1 := by
    unfold sign minusOneSign
    split <;> decide
  have castDvd : (d : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr factor
  have constraint : (d : Int) ∣ 15*((4*u)^2-1) := by
    rw [show (4*u)^2-1 = (4*m)^2-1 by change (4*(sign*m))^2-1 = _; grind only]
    exact Int.dvd_trans castDvd (dvd_signedFullTwistIndex_of_unitJones_power w m n knot unit)
  have cubic : (d : Int) ∣ (4*u-1)*(6*u^2-4*u-1) := Int.dvd_trans castDvd
    (dvd_signedFullTwistIndex_of_unitJones_power_reflected w m n positive knot unit)
  have aligned := dvd_of_twist_cubic_and_square (d : Int) u three five constraint cubic
  have scaled := Int.dvd_trans aligned (Int.dvd_mul_left sign (4*u-1))
  rwa [show sign*(4*u-1) = 4*m-sign by change sign*(4*(sign*m)-1) = _; grind only] at scaled

private theorem dvd_of_shifted_eulerDegree {d degree c scale weight shift replacement : Int}
    (product : d ∣ degree*c) (aligned : d ∣ shift)
    (sum : scale*degree+weight*shift = replacement) (scalarDvd : replacement ∣ 30) :
    d ∣ 30*c := by
  have replaced : d ∣ replacement*c := by
    obtain ⟨a,ha⟩ := product
    obtain ⟨b,hb⟩ := aligned
    refine ⟨scale*a+weight*b*c, ?_⟩
    calc
      replacement*c = scale*(degree*c)+weight*shift*c := by rw [← sum]; grind only
      _ = _ := by rw [ha,hb]; grind only
  exact Int.dvd_trans replaced (Int.mul_dvd_mul_right c scalarDvd)

/-- The Jones coefficient equation fixes the writhe at the signed four-strand
unknot bound when a divisor aligns the twist and does not divide thirty. -/
theorem writhe_eq_unknotSign_of_unitJones_signedPower_of_divisor
    (w : BraidWord 3) (m : Int) (n d : Nat) (positive : 0 < n) (large : 1 < d)
    (factor : d ∣ n) (notSmall : ¬ d ∣ 30)
    (three : Int.gcd (d : Int) 3 = 1 ∨ (27 : Int) ∣ (d : Int))
    (five : Int.gcd (d : Int) 5 = 1 ∨ (25 : Int) ∣ (d : Int))
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    writhe (addSignedFullTwists m power) = 3*sign := by
  let power := (List.replicate n w).flatten
  let sign := minusOneSign (-((writhe power+1)/2))
  let e := -sign
  let wr := writhe (addSignedFullTwists m power)
  let k := (wr+1)/2
  let ep := e-4*m+1
  let ez := e-4*m
  let em := e-4*m-1
  let ef := e-6*m
  let bp := coefficient (standardTracePolynomial power) ep
  let bz := coefficient (standardTracePolynomial power) ez
  let bm := coefficient (standardTracePolynomial power) em
  let bf := coefficient (foldedTracePolynomial power) ef
  have align : (d : Int) ∣ 4*m-sign :=
    aligned_twist_of_divisor_in_range w m n d positive factor three five knot unit
  have castDvd : (d : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr factor
  have signs : sign = 1 ∨ sign = -1 := by unfold sign minusOneSign; split <;> simp
  have dThree : 3 ≤ d := by
    have neTwo : d ≠ 2 := by
      intro two
      exact notSmall (two ▸ (by decide : (2 : Nat) ∣ 30))
    omega
  have hp : (d : Int) ∣ 30*bp := by
    have div : (d : Int) ∣ ep*bp := Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive ep).1
    have eq : 1*ep+1*(4*m-sign) = -2*sign+1 := by dsimp [ep,e]; omega
    exact dvd_of_shifted_eulerDegree div align eq
      (by rcases signs with a | a <;> rw [a] <;> decide)
  have hz : (d : Int) ∣ 30*bz := by
    have div : (d : Int) ∣ ez*bz := Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive ez).1
    have eq : 1*ez+1*(4*m-sign) = -2*sign := by dsimp [ez,e]; omega
    exact dvd_of_shifted_eulerDegree div align eq
      (by rcases signs with a | a <;> rw [a] <;> decide)
  have hm : (d : Int) ∣ 30*bm := by
    have div : (d : Int) ∣ em*bm := Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive em).1
    have eq : 1*em+1*(4*m-sign) = -2*sign-1 := by dsimp [em,e]; omega
    exact dvd_of_shifted_eulerDegree div align eq
      (by rcases signs with a | a <;> rw [a] <;> decide)
  have hf : (d : Int) ∣ 30*bf := by
    have div : (d : Int) ∣ ef*bf := Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive ef).2
    have eq : 2*ef+3*(4*m-sign) = -5*sign := by dsimp [ef,e]; omega
    exact dvd_of_shifted_eulerDegree div align eq
      (by rcases signs with a | a <;> rw [a] <;> decide)
  have monomial : e = -k ∨ e = 1-k := by
    have constant : coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e = 1 := by
      dsimp only [e]
      rcases signs with a | a <;> rw [a] <;> decide +kernel
    have eq := unitJones_signedFullTwist_trace_coefficient power m e knot unit
    change coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e+bp+bz+bm+bf =
      (if e = -k then 1 else 0)+(if e = 1-k then 1 else 0) at eq
    rw [constant] at eq
    by_cases left : e = -k
    · exact Or.inl left
    by_cases right : e = 1-k
    · exact Or.inr right
    exfalso
    rw [ite_eq_right left, ite_eq_right right, Int.zero_add] at eq
    obtain ⟨p,hp⟩ := hp
    obtain ⟨z,hz⟩ := hz
    obtain ⟨r,hr⟩ := hm
    obtain ⟨f,hf⟩ := hf
    have scaled : 30+30*bp+30*bz+30*bm+30*bf = 0 := by omega
    have thirty : (d : Int) ∣ 30 :=
      ⟨-p-z-r-f, by rw [hp,hz,hr,hf] at scaled; grind only⟩
    exact notSmall (Int.natCast_dvd_natCast.mp thirty)
  have wrDiv : (d : Int) ∣ wr-3*sign := by
    change (d : Int) ∣ writhe (addSignedFullTwists m (List.replicate n w).flatten)-3*sign
    rw [writhe_signedFullTwist_replicate,
      show (n : Int)*writhe w+12*m-3*sign = (n : Int)*writhe w+3*(4*m-sign) by omega]
    exact Int.dvd_add (Int.dvd_trans castDvd (Int.dvd_mul_right ..))
      (Int.dvd_trans align (Int.dvd_mul_left ..))
  have wrOdd : wr % 2 = 1 := writhe_odd_of_fourKnot (addSignedFullTwists m power) knot
  have kEq : wr = 2*k-1 := by dsimp [k]; omega
  have bound : (wr-3*sign).natAbs < (d : Int).natAbs := by
    change (wr-3*sign).natAbs < d
    change -sign = -k ∨ -sign = 1-k at monomial
    rcases monomial with a | a <;> rcases signs with b | b <;> omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs wrDiv bound
  change wr = 3*sign
  omega

/-- A nontrivial power divisor coprime to fifteen fixes the total writhe. -/
theorem writhe_eq_unknotSign_of_unitJones_signedPower_of_coprime_divisor
    (w : BraidWord 3) (m : Int) (n d : Nat) (positive : 0 < n) (large : 1 < d)
    (factor : d ∣ n) (coprime : d.Coprime 15)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    writhe (addSignedFullTwists m power) = 3*sign := by
  have three : Int.gcd (d : Int) 3 = 1 := by
    simpa [Int.gcd] using coprime.coprime_dvd_right (by decide : (3 : Nat) ∣ 15)
  have five : Int.gcd (d : Int) 5 = 1 := by
    simpa [Int.gcd] using coprime.coprime_dvd_right (by decide : (5 : Nat) ∣ 15)
  have notSmall : ¬ d ∣ 30 := by
    intro small
    have two : d ∣ 2 := coprime.dvd_of_dvd_mul_left (show d ∣ 15*2 from small)
    have align := aligned_twist_of_divisor_in_range w m n d positive factor
      (.inl three) (.inl five) knot unit
    have atMostTwo := Nat.le_of_dvd (by decide : 0 < 2) two
    have dTwo : d = 2 := by omega
    rw [dTwo] at align
    have impossible := align
    dsimp only [minusOneSign] at impossible
    split at impossible <;> omega
  exact writhe_eq_unknotSign_of_unitJones_signedPower_of_divisor w m n d positive large
    factor notSmall (.inl three) (.inl five) knot unit

/-- A power exponent divisible by twenty-five or twenty-seven fixes the total writhe. -/
theorem writhe_eq_unknotSign_of_unitJones_signedPower_of_prime_power_divisor
    (w : BraidWord 3) (m : Int) (n : Nat) (positive : 0 < n)
    (factor : 25 ∣ n ∨ 27 ∣ n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    writhe (addSignedFullTwists m power) = 3*sign := by
  rcases factor with factor25 | factor27
  · exact writhe_eq_unknotSign_of_unitJones_signedPower_of_divisor w m n 25 positive
      (by decide) factor25 (by decide) (by decide) (by decide) knot unit
  · exact writhe_eq_unknotSign_of_unitJones_signedPower_of_divisor w m n 27 positive
      (by decide) factor27 (by decide) (by decide) (by decide) knot unit

private theorem gcd_five_of_emod_ne_zero {e : Int} (nonzero : e % 5 ≠ 0) :
    Int.gcd 5 e = 1 := by
  have reduced : Int.gcd 5 e = Int.gcd 5 (e % 5) := by
    calc
      Int.gcd 5 e = Int.gcd 5 (e % 5+(e / 5)*5) :=
        congrArg (Int.gcd 5) (Int.emod_add_ediv_mul e 5).symm
      _ = Int.gcd 5 (e % 5) := Int.gcd_add_mul_right_right ..
  rw [reduced]
  have residues : e % 5 = 1 ∨ e % 5 = 2 ∨ e % 5 = 3 ∨ e % 5 = 4 := by omega
  rcases residues with h | h | h | h <;> rw [h] <;> decide

private theorem not_dvd_twistIndex_of_unitJones_signedPower
    (w : BraidWord 3) (m : Int) (n d : Nat) (positive : 0 < n) (large : 1 < d) (factor : d ∣ n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    ¬ (d : Int) ∣ m := by
  intro dividesM
  let correction := 2*m*(2-foldedTraceAtMinusOneInt (List.replicate n w).flatten)
  have dividesCorrection : (d : Int) ∣ correction :=
    Int.dvd_trans (Int.dvd_trans dividesM (Int.dvd_mul_left 2 m)) (Int.dvd_mul_right ..)
  have castDvd : (d : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr factor
  have impossible := Int.dvd_coe_gcd castDvd dividesCorrection
  rw [show Int.gcd (n : Int) correction = 1 from
    unitJones_signedFullTwist_power_gcd_eq_one w m n positive knot unit] at impossible
  have bound := Int.le_of_dvd (by decide : (0 : Int) < 1) impossible
  omega

/-- If the power exponent is a multiple of five, the twist index modulo
five determines the total writhe of a unit-Jones knot closure. -/
theorem writhe_eq_twistResidue_of_unitJones_signedPower_of_five_dvd
    (w : BraidWord 3) (m : Int) (n : Nat) (positive : 0 < n) (factor : 5 ∣ n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    writhe (addSignedFullTwists m (List.replicate n w).flatten) = 2*(m % 5)-5 := by
  let power := (List.replicate n w).flatten
  let wr := writhe (addSignedFullTwists m power)
  let k := (wr+1)/2
  let r := m % 5
  let e : Int := if r = 1 then 2 else 2-r
  have castDvd : (5 : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr factor
  have rNonzero : r ≠ 0 := by
    have := not_dvd_twistIndex_of_unitJones_signedPower w m n 5 positive (by decide) factor knot unit
    dsimp [r]
    omega
  have residues : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by dsimp [r] at *; omega
  have degreeStandard (i : Int) (bounds : -1 ≤ i ∧ i ≤ 1) : (e-4*m+i) % 5 ≠ 0 := by
    dsimp only [e]
    rcases residues with h | h | h | h <;> rw [h] <;> dsimp only [r] at h <;> omega
  have degreeFolded : (e-6*m) % 5 ≠ 0 := by
    dsimp only [e]
    rcases residues with h | h | h | h <;> rw [h] <;> dsimp only [r] at h <;> omega
  have std (i : Int) (bounds : -1 ≤ i ∧ i ≤ 1) :
      (5 : Int) ∣ coefficient (standardTracePolynomial power) (e-4*m+i) := by
    exact dvd_cancel_coprime_factor (gcd_five_of_emod_ne_zero (degreeStandard i bounds))
      (Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive (e-4*m+i)).1)
  have fold : (5 : Int) ∣ coefficient (foldedTracePolynomial power) (e-6*m) :=
    dvd_cancel_coprime_factor (gcd_five_of_emod_ne_zero degreeFolded)
      (Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive (e-6*m)).2)
  have constant : coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e = 1 := by
    dsimp only [e]
    rcases residues with h | h | h | h <;> rw [h] <;> decide +kernel
  have eq := unitJones_signedFullTwist_trace_coefficient power m e knot unit
  rw [constant] at eq
  have zero := std 0 (by decide)
  rw [Int.add_zero] at zero
  have monomial : e = -k ∨ e = 1-k := by
    by_cases first : e = -k
    · exact .inl first
    by_cases second : e = 1-k
    · exact .inr second
    change 1 + coefficient (standardTracePolynomial power) (e-4*m+1) +
      coefficient (standardTracePolynomial power) (e-4*m) +
      coefficient (standardTracePolynomial power) (e-4*m-1) +
      coefficient (foldedTracePolynomial power) (e-6*m) =
      (if e = -k then 1 else 0)+(if e = 1-k then 1 else 0) at eq
    rw [ite_eq_right first, ite_eq_right second] at eq
    have plus := std 1 (by decide)
    have minus := std (-1) (by decide)
    rw [Int.add_neg_eq_sub] at minus
    omega
  have wrOdd : wr % 2 = 1 := writhe_odd_of_fourKnot (addSignedFullTwists m power) knot
  have wrCast : (5 : Int) ∣ wr-12*m := by
    change (5 : Int) ∣ writhe (addSignedFullTwists m (List.replicate n w).flatten)-12*m
    rw [writhe_signedFullTwist_replicate, Int.add_sub_cancel]
    exact Int.dvd_trans castDvd (Int.dvd_mul_right ..)
  have kEq : wr = 2*k-1 := by dsimp [k]; omega
  change wr = 2*r-5
  dsimp only [e] at monomial
  rcases residues with h | h | h | h <;> rw [h] at monomial ⊢ <;>
    dsimp only [r] at h <;> omega

private theorem gcd_three_of_emod_ne_zero {e : Int} (nonzero : e % 3 ≠ 0) :
    Int.gcd 3 e = 1 := by
  calc
    Int.gcd 3 e = Int.gcd 3 (e % 3+(e / 3)*3) :=
      congrArg (Int.gcd 3) (Int.emod_add_ediv_mul e 3).symm
    _ = Int.gcd 3 (e % 3) := Int.gcd_add_mul_right_right ..
    _ = 1 := by
      have residues : e % 3 = 1 ∨ e % 3 = 2 := by omega
      rcases residues with h | h <;> rw [h] <;> decide

private theorem fixedBlock_coefficient (e : Int) :
    coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e =
      if -2 ≤ e ∧ e ≤ 2 then 1 else 0 := by
  by_cases inside : -2 ≤ e ∧ e ≤ 2
  · have degrees : e = -2 ∨ e = -1 ∨ e = 0 ∨ e = 1 ∨ e = 2 := by omega
    rcases degrees with h | h | h | h | h <;> rw [h] <;> decide
  · simp [coefficient, inside, show e ≠ -2 by omega, show e ≠ -1 by omega,
      show e ≠ 0 by omega, show e ≠ 1 by omega, show e ≠ 2 by omega]

/-- If three divides the power exponent, folded trace reciprocity forces
a unit-Jones knot closure after signed full twists to have writhe three
or minus three. -/
theorem writhe_eq_three_or_negThree_of_unitJones_signedPower_of_three_dvd
    (w : BraidWord 3) (m : Int) (n : Nat) (positive : 0 < n) (factor : 3 ∣ n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
    wr = 3 ∨ wr = -3 := by
  let power := (List.replicate n w).flatten
  let wr := writhe (addSignedFullTwists m power)
  let k := (wr+1)/2
  let p (x : Int) := coefficient (standardTracePolynomial power) (x-4*m)
  let q (x : Int) := coefficient (foldedTracePolynomial power) (x-6*m)
  let base (x : Int) : Int := if -2 ≤ x ∧ x ≤ 2 then 1 else 0
  let rhs (x : Int) : Int := (if x = -k then 1 else 0)+(if x = 1-k then 1 else 0)
  have traceEq (x : Int) : base x+p (x+1)+p x+p (x-1)+q x = rhs x := by
    have eq := unitJones_signedFullTwist_trace_coefficient power m x knot unit
    rw [fixedBlock_coefficient] at eq
    simpa only [base, p, q, rhs, k, wr, show x+1-4*m = x-4*m+1 by omega,
      show x-1-4*m = x-4*m-1 by omega] using eq
  have castDvd : (3 : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr factor
  have wrOdd : wr % 2 = 1 := writhe_odd_of_fourKnot (addSignedFullTwists m power) knot
  have wrDiv : (3 : Int) ∣ wr := by
    change (3 : Int) ∣ writhe (addSignedFullTwists m (List.replicate n w).flatten)
    rw [writhe_signedFullTwist_replicate]
    exact Int.dvd_add (Int.dvd_trans castDvd (Int.dvd_mul_right ..)) (by omega)
  have kEq : wr = 2*k-1 := by dsimp [k]; omega
  have kMod : k % 3 = 2 := by omega
  have mMod : m % 3 = 1 ∨ m % 3 = 2 := by
    have := not_dvd_twistIndex_of_unitJones_signedPower w m n 3 positive (by decide) factor knot unit
    omega
  have pZero (x : Int) (off : (x-4*m) % 3 ≠ 0) : (3 : Int) ∣ p x :=
    dvd_cancel_coprime_factor (gcd_three_of_emod_ne_zero off)
      (Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive (x-4*m)).1)
  have qZero (x : Int) (off : x % 3 ≠ 0) : (3 : Int) ∣ q x :=
    dvd_cancel_coprime_factor (gcd_three_of_emod_ne_zero (show (x-6*m) % 3 ≠ 0 by omega))
      (Int.dvd_trans castDvd (power_dvd_eulerTraceCoefficients w n positive (x-6*m)).2)
  have rhsHere (x : Int) (multiple : x % 3 = 0) : rhs x = 0 := by
    dsimp [rhs]
    split <;> split <;> omega
  have reflects (x : Int) : q (wr-x) = -q x := by
    have total : wr = writhe power+12*m := writhe_signedFullTwist m power
    have powerOdd : writhe power % 2 = 1 := by omega
    dsimp only [q]
    rw [show wr-x-6*m = writhe power-(x-6*m) by omega]
    exact foldedTracePolynomial_coefficient_at_reflection power (x-6*m) powerOdd
  have paired (a b : Int) (aMod : a % 3 = 0)
      (pair : ∀ x : Int, x % 3 = 0 →
        (3 : Int) ∣ q x - ((if x = a then 1 else 0)-(if x = b then 1 else 0))) :
      a = b ∨ wr-a = b := by
    by_cases same : a = b
    · exact .inl same
    by_cases opposite : wr-a = b
    · exact .inr opposite
    have first := pair a aMod
    have reflected := pair (wr-a) (by omega)
    rw [ite_eq_left rfl, ite_eq_right same] at first
    rw [ite_eq_right (show wr-a ≠ a by omega), ite_eq_right opposite, reflects] at reflected
    omega
  rcases mMod with one | two
  · have pair (x : Int) (multiple : x % 3 = 0) :
        (3 : Int) ∣ q x - ((if x = -3 then 1 else 0)-(if x = -k-1 then 1 else 0)) := by
      have here := traceEq x
      have other := traceEq (x+1)
      rw [show x+1+1 = x+2 by omega, Int.add_sub_cancel] at other
      have baseDiff : base (x+1)-base x = if x = -3 then 1 else 0 := by
        dsimp [base]
        split <;> split <;> split <;> omega
      have otherRhs : rhs (x+1) = if x = -k-1 then 1 else 0 := by
        dsimp [rhs]
        split <;> split <;> split <;> omega
      rw [rhsHere x multiple] at here
      rw [otherRhs] at other
      have x0 := pZero x (by omega)
      have x1 := pZero (x-1) (by omega)
      have x2 := pZero (x+2) (by omega)
      have folded := qZero (x+1) (by omega)
      omega
    have ends := paired (-3) (-k-1) (by decide) pair
    change wr = 3 ∨ wr = -3
    omega
  · have pair (x : Int) (multiple : x % 3 = 0) :
        (3 : Int) ∣ q x - ((if x = 3 then 1 else 0)-(if x = 2-k then 1 else 0)) := by
      have here := traceEq x
      have other := traceEq (x-1)
      rw [Int.sub_add_cancel, show x-1-1 = x-2 by omega] at other
      have baseDiff : base (x-1)-base x = if x = 3 then 1 else 0 := by
        dsimp [base]
        split <;> split <;> split <;> omega
      have otherRhs : rhs (x-1) = if x = 2-k then 1 else 0 := by
        dsimp [rhs]
        split <;> split <;> split <;> omega
      rw [rhsHere x multiple] at here
      rw [otherRhs] at other
      have x0 := pZero x (by omega)
      have x1 := pZero (x+1) (by omega)
      have x2 := pZero (x-2) (by omega)
      have folded := qZero (x-1) (by omega)
      omega
    have ends := paired 3 (2-k) (by decide) pair
    change wr = 3 ∨ wr = -3
    omega

private theorem coprime15_of_not_dvd_three_and_five (n : Nat)
    (notThree : ¬ 3 ∣ n) (notFive : ¬ 5 ∣ n) : n.Coprime 15 := by
  have three : n.Coprime 3 := by
    change n.gcd 3 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have residues : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases residues with h | h <;> rw [h] <;> decide
  have five : n.Coprime 5 := by
    change n.gcd 5 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have residues : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases residues with h | h | h | h <;> rw [h] <;> decide
  exact Nat.coprime_mul_iff_right.mpr ⟨three, five⟩

/-- A signed full twist of a proper power can have unit Jones only at
writhe between minus three and three. -/
theorem writhe_bound_of_unitJones_signedProperPower
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
    (-3 ≤ wr ∧ wr ≤ 3) := by
  have positive : 0 < n := by omega
  by_cases three : 3 ∣ n
  · have wr := writhe_eq_three_or_negThree_of_unitJones_signedPower_of_three_dvd
      w m n positive three knot unit
    dsimp at wr ⊢
    omega
  by_cases five : 5 ∣ n
  · have wr := writhe_eq_twistResidue_of_unitJones_signedPower_of_five_dvd
      w m n positive five knot unit
    have nonzero := not_dvd_twistIndex_of_unitJones_signedPower w m n 5 positive (by decide)
      five knot unit
    dsimp
    omega
  have wr := writhe_eq_unknotSign_of_unitJones_signedPower_of_coprime_divisor
    w m n n positive proper (Nat.dvd_refl n) (coprime15_of_not_dvd_three_and_five n three five)
    knot unit
  dsimp at wr ⊢
  split at wr <;> omega

/-- The writhe of a unit-Jones knot that is a signed full twist of a
proper four-strand power lies in `{-3, -1, 1, 3}`. -/
theorem writhe_cases_of_unitJones_signedProperPower
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
    wr = -3 ∨ wr = -1 ∨ wr = 1 ∨ wr = 3 := by
  have bounds := writhe_bound_of_unitJones_signedProperPower w m n proper knot unit
  have odd := writhe_odd_of_fourKnot _ knot
  dsimp only at bounds ⊢
  omega

/-- Exponent five is necessary if a unit-Jones signed four-strand
proper power has writhe one or minus one. -/
theorem exponent_eq_five_of_unitJones_signedProperPower_of_unitWrithe
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (mixed : let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
      wr = 1 ∨ wr = -1) :
    n = 5 := by
  have positive : 0 < n := by omega
  have notThree : ¬ 3 ∣ n := by
    intro three
    have wr := writhe_eq_three_or_negThree_of_unitJones_signedPower_of_three_dvd
      w m n positive three knot unit
    dsimp at wr mixed
    omega
  have impossible (d : Nat) (large : 1 < d) (factor : d ∣ n) (coprime : d.Coprime 15) : False := by
    have wr := writhe_eq_unknotSign_of_unitJones_signedPower_of_coprime_divisor
      w m n d positive large factor coprime knot unit
    dsimp at wr mixed
    split at wr <;> omega
  have five : 5 ∣ n := by
    by_cases h : 5 ∣ n
    · exact h
    · exact (impossible n proper (Nat.dvd_refl n) (coprime15_of_not_dvd_three_and_five n notThree h)).elim
  have notTwentyFive : ¬ 25 ∣ n := by
    intro h
    have wr := writhe_eq_unknotSign_of_unitJones_signedPower_of_prime_power_divisor
      w m n positive (.inl h) knot unit
    dsimp at wr mixed
    split at wr <;> omega
  obtain ⟨d,hd⟩ := five
  have factor : d ∣ n := ⟨5, by rw [hd, Nat.mul_comm]⟩
  have dNotThree : ¬ 3 ∣ d := fun h => notThree (Nat.dvd_trans h factor)
  have dNotFive : ¬ 5 ∣ d := by
    intro h
    obtain ⟨a,ha⟩ := h
    apply notTwentyFive
    exact ⟨a, by rw [hd,ha,← Nat.mul_assoc]⟩
  have notLarge : ¬ 1 < d :=
    fun h => impossible d h factor (coprime15_of_not_dvd_three_and_five d dNotThree dNotFive)
  omega

/-- Apart from exponent five, a signed four-strand proper power with
unit Jones and knot closure has total writhe minus three or three. -/
theorem writhe_eq_three_or_negThree_of_unitJones_signedProperPower_of_ne_five
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n) (notFive : n ≠ 5)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
    wr = 3 ∨ wr = -3 := by
  let u := addSignedFullTwists m (List.replicate n w).flatten
  have odd := writhe_odd_of_fourKnot u knot
  have bounds := writhe_bound_of_unitJones_signedProperPower w m n proper knot unit
  change -3 ≤ writhe u ∧ writhe u ≤ 3 at bounds
  change writhe u = 3 ∨ writhe u = -3
  by_cases mixed : writhe u = 1 ∨ writhe u = -1
  · exact (notFive (exponent_eq_five_of_unitJones_signedProperPower_of_unitWrithe
      w m n proper knot unit mixed)).elim
  · omega

/-- At writhe one or minus one, the unit-Jones signed power case has
a representative with two outer full twists and a five-fold seed of
writhe five or minus five. The Artin moves preserve its Markov class. -/
theorem exists_normalized_unitWrithe_signedProperPower
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (mixed : let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
      wr = 1 ∨ wr = -1) :
    let original := addSignedFullTwists m (List.replicate n w).flatten
    let wr := writhe original
    ∃ seed : BraidWord 3, writhe seed = 5*wr ∧
      MarkovEquivalent ⟨3,original⟩
        ⟨3,addSignedFullTwists (-2*wr) (List.replicate 5 seed).flatten⟩ := by
  have five := exponent_eq_five_of_unitJones_signedProperPower_of_unitWrithe
    w m n proper knot unit mixed
  subst n
  let original := addSignedFullTwists m (List.replicate 5 w).flatten
  let wr := writhe original
  let j := (m+2*wr)/5
  let seed := addSignedFullTwists j w
  have residue : wr = 2*(m % 5)-5 :=
    writhe_eq_twistResidue_of_unitJones_signedPower_of_five_dvd
      w m 5 (by decide) (by decide) knot unit
  have index : -2*wr+5*j = m := by dsimp only [j]; omega
  have seedWrithe : writhe seed = 5*wr := by
    have old : wr = (5 : Int)*writhe w+12*m := writhe_signedFullTwist_replicate w m 5
    dsimp only [seed]
    rw [writhe_signedFullTwist]
    omega
  have move := (signedFullTwist_of_power_shift (-2*wr) j 5 w).markov
  rw [show -2*wr+((5 : Nat) : Int)*j = m from index] at move
  exact ⟨seed,seedWrithe,move⟩

/-- Modulo five the normalized unit-writhe fifth power determines
the shifted standard and folded trace coefficients. -/
theorem normalized_fifthPower_trace_residues
    (w : BraidWord 3) (s : Int) (sign : s = 1 ∨ s = -1)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2*s) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s) (List.replicate 5 w).flatten⟩ = oneCoefficient)
    (wr : writhe (addSignedFullTwists (-2*s) (List.replicate 5 w).flatten) = s) :
    let power := (List.replicate 5 w).flatten
    ∀ e : Int,
      ((5 : Int) ∣ coefficient (standardTracePolynomial power) (e+8*s)+(if e = 2*s then 1 else 0)) ∧
      ((5 : Int) ∣ coefficient (foldedTracePolynomial power) (e+12*s)-
        ((if e = 3*s then 1 else 0)-(if e = -2*s then 1 else 0))) := by
  let power := (List.replicate 5 w).flatten
  let p (x : Int) := coefficient (standardTracePolynomial power) (x+8*s)
  let q (x : Int) := coefficient (foldedTracePolynomial power) (x+12*s)
  let base (x : Int) : Int := if -2 ≤ x ∧ x ≤ 2 then 1 else 0
  let k := (s+1)/2
  let rhs (x : Int) : Int := (if x = -k then 1 else 0)+(if x = 1-k then 1 else 0)
  have equation (x : Int) : base x+p (x+s)+p x+p (x-s)+q x = rhs x := by
    have eq := unitJones_signedFullTwist_trace_coefficient power (-2*s) x knot unit
    rw [fixedBlock_coefficient, wr,
      show x-4*(-2*s)+1 = x+1+8*s by omega,
      show x-4*(-2*s) = x+8*s by omega,
      show x+8*s-1 = x-1+8*s by omega,
      show x-6*(-2*s) = x+12*s by omega] at eq
    change base x+p (x+1)+p x+p (x-1)+q x = rhs x at eq
    rcases sign with h | h
    · simpa only [h] using eq
    · rw [h]
      have plus : x+(-1 : Int) = x-1 := by omega
      have minus : x-(-1 : Int) = x+1 := by omega
      rw [plus,minus]
      omega
  have pZero (x : Int) (off : (x+8*s) % 5 ≠ 0) : (5 : Int) ∣ p x :=
    dvd_cancel_coprime_factor (gcd_five_of_emod_ne_zero off)
      (power_dvd_eulerTraceCoefficients w 5 (by decide) (x+8*s)).1
  have qZero (x : Int) (off : (x+12*s) % 5 ≠ 0) : (5 : Int) ∣ q x :=
    dvd_cancel_coprime_factor (gcd_five_of_emod_ne_zero off)
      (power_dvd_eulerTraceCoefficients w 5 (by decide) (x+12*s)).2
  have baseStandard (x : Int) (on : (x+8*s) % 5 = 0) :
      base x = if x = 2*s then 1 else 0 := by
    dsimp only [base]
    rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
  have baseFolded (x : Int) (on : (x+12*s) % 5 = 0) :
      base x = if x = -2*s then 1 else 0 := by
    dsimp only [base]
    rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
  have rhsZero (x : Int) (on : (x+8*s) % 5 = 0 ∨ (x+12*s) % 5 = 0) :
      rhs x = 0 := by
    dsimp only [rhs,k]
    rcases sign with h | h <;> simp only [h] at on ⊢ <;> omega
  have std (x : Int) : (5 : Int) ∣ p x+(if x = 2*s then 1 else 0) := by
    by_cases on : (x+8*s) % 5 = 0
    · have offPlus : (x+s+8*s) % 5 ≠ 0 := by
        rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
      have offMinus : (x-s+8*s) % 5 ≠ 0 := by
        rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
      have offFold : (x+12*s) % 5 ≠ 0 := by
        rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
      have eq := equation x
      rw [baseStandard x on, rhsZero x (.inl on)] at eq
      have plus := pZero (x+s) offPlus
      have minus := pZero (x-s) offMinus
      have fold := qZero x offFold
      omega
    · have absent : x ≠ 2*s := by
        rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
      simpa only [ite_eq_right absent, Int.add_zero] using pZero x on
  dsimp only
  intro e
  refine ⟨std e, ?_⟩
  change (5 : Int) ∣ q e-((if e = 3*s then 1 else 0)-(if e = -2*s then 1 else 0))
  by_cases on : (e+12*s) % 5 = 0
  · have eq := equation e
    rw [baseFolded e on, rhsZero e (.inr on)] at eq
    have absentPlus : e+s ≠ 2*s := by
      rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
    have absentCenter : e ≠ 2*s := by
      rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
    have plus := std (e+s)
    have center := std e
    have minus := std (e-s)
    rw [ite_eq_right absentPlus, Int.add_zero] at plus
    rw [ite_eq_right absentCenter, Int.add_zero] at center
    simp only [show (e-s = 2*s) ↔ e = 3*s by omega] at minus
    omega
  · have absentHigh : e ≠ 3*s := by
      rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
    have absentLow : e ≠ -2*s := by
      rcases sign with h | h <;> rw [h] at on ⊢ <;> omega
    simpa only [ite_eq_right absentHigh, ite_eq_right absentLow, Int.sub_zero] using qZero e on

/-- The normalized unit-writhe fifth-power condition fixes both
seed trace polynomials modulo five, at every Laurent degree. -/
theorem normalized_fifthPower_seedTrace_residues
    (w : BraidWord 3) (s : Int) (sign : s = 1 ∨ s = -1)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2*s) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s) (List.replicate 5 w).flatten⟩ = oneCoefficient)
    (wr : writhe (addSignedFullTwists (-2*s) (List.replicate 5 w).flatten) = s) (e : Int) :
    ((5 : Int) ∣ coefficient (standardTracePolynomial w) e+(if e = 2*s then 1 else 0)) ∧
    ((5 : Int) ∣ coefficient (foldedTracePolynomial w) e-
      ((if e = 3*s then 1 else 0)-(if e = 2*s then 1 else 0))) := by
  let power := (List.replicate 5 w).flatten
  have normalized := normalized_fifthPower_trace_residues w s sign knot unit wr
  have frobenius := fifthPower_traceCoefficients_congruence w e
  have stand := (normalized (5*e-8*s)).1
  have fold := (normalized (5*e-12*s)).2
  change (5 : Int) ∣ coefficient (standardTracePolynomial power) (5*e-8*s+8*s)+
    (if 5*e-8*s = 2*s then 1 else 0) at stand
  change (5 : Int) ∣ coefficient (foldedTracePolynomial power) (5*e-12*s+12*s)-
    ((if 5*e-12*s = 3*s then 1 else 0)-(if 5*e-12*s = -2*s then 1 else 0)) at fold
  simp only [Int.sub_add_cancel, show 5*e-8*s = 2*s ↔ e = 2*s by omega] at stand
  simp only [Int.sub_add_cancel, show 5*e-12*s = 3*s ↔ e = 3*s by omega,
    show 5*e-12*s = -2*s ↔ e = 2*s by omega] at fold
  exact ⟨by
    have div := Int.dvd_sub stand frobenius.1
    change (5 : Int) ∣
      coefficient (standardTracePolynomial power) (5*e)+(if e = 2*s then 1 else 0)-
        (coefficient (standardTracePolynomial power) (5*e)-coefficient (standardTracePolynomial w) e) at div
    omega, by
    have div := Int.dvd_sub fold frobenius.2
    change (5 : Int) ∣
      coefficient (foldedTracePolynomial power) (5*e)-
        ((if e = 3*s then 1 else 0)-(if e = 2*s then 1 else 0))-
        (coefficient (foldedTracePolynomial power) (5*e)-coefficient (foldedTracePolynomial w) e) at div
    omega⟩

end LaurentCoefficients

end Jones.TL₄
