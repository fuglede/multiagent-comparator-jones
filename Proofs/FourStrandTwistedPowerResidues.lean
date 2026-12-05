import Proofs.FourStrandProperPowers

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

end Jones.TL₄
