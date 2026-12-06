import Proofs.FourStrandTwistedPowerResidues

/-!
At parameter one-sixteenth the folded Burau block constrains
signed full twists of proper powers with writhe one or minus one.
-/

namespace Jones.TL₄

open Lean.Grind
open BurauNormalForm (Matrix crossingMatrix)
open BurauNormalForm.Matrix (mul_eq product trace scalar scalar_mul trace_scalar_mul mul_assoc one_mul mul_one one_eq)

private def det (A : Matrix Rat) : Rat := A.a*A.d-A.b*A.c

private def subtractScalar (B : Matrix Rat) (l : Rat) : Matrix Rat :=
  ⟨B.a-l,B.b,B.c,B.d-l⟩

private def power (A : Matrix Rat) : Nat → Matrix Rat
  | 0 => 1
  | n+1 => A*power A n

private theorem commutes_power (A : Matrix Rat) (n : Nat) :
    A*power A n = power A n*A := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, mul_assoc, ← ih]

private theorem commutes_scalar (A : Matrix Rat) (s : Rat) :
    scalar s*A = A*scalar s := by
  ext <;> simp only [mul_eq, product, scalar] <;> grind

private theorem shifted_commutes (A B : Matrix Rat) (l : Rat) (commute : A*B = B*A) :
    A*subtractScalar B l = subtractScalar B l*A := by
  have ea := congrArg Matrix.a commute
  have eb := congrArg Matrix.b commute
  have ec := congrArg Matrix.c commute
  have ed := congrArg Matrix.d commute
  simp only [mul_eq, product] at ea eb ec ed
  ext <;> simp only [subtractScalar, mul_eq, product] <;> grind only

private theorem rankOne_triple (P A : Matrix Rat) (singular : det P = 0) :
    P*A*P = scalar ((trace (A*P)))*P := by
  dsimp [det] at singular
  ext <;> simp only [mul_eq, product, trace, scalar] <;> grind only

private theorem rankOne_square (P : Matrix Rat) (singular : det P = 0) :
    P*P = scalar (trace P)*P := by
  simpa only [one_mul, mul_one] using rankOne_triple P 1 singular

private theorem mul_eq_scale_of_commutes_rankOne (A P : Matrix Rat)
    (singular : det P = 0) (nonzero : (trace P) ≠ 0) (commute : A*P = P*A) :
    A*P = scalar ((trace (A*P)) / (trace P))*P := by
  let s := (trace P)
  let r := (trace (A*P))
  have scaled : scalar s*(A*P) = scalar r*P := by
    calc
      scalar s*(A*P) = A*(scalar s*P) := by
        rw [← mul_assoc, commutes_scalar A, mul_assoc]
      _ = A*(P*P) := by rw [rankOne_square P singular]
      _ = P*A*P := by rw [← mul_assoc, commute]
      _ = scalar r*P := rankOne_triple P A singular
  have h := congrArg (fun M => scalar s⁻¹ * M) scaled
  have inv : s⁻¹*s = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel _ nonzero
  rw [← mul_assoc (scalar s⁻¹) (scalar s) (A*P), ← mul_assoc (scalar s⁻¹) (scalar r) P,
    scalar_mul, scalar_mul, inv, ← one_eq, one_mul] at h
  simpa only [Rat.div_def, Rat.mul_comm s⁻¹ r] using h

private theorem power_mul_rankOne (A P : Matrix Rat) (n : Nat) (r : Rat)
    (eigen : A*P = scalar r*P) :
    power A n*P = scalar (r^n)*P := by
  induction n with
  | zero => simp [power, ← one_eq]
  | succ n ih =>
    rw [power, mul_assoc, ih, ← mul_assoc, ← commutes_scalar A, mul_assoc, eigen,
      ← mul_assoc, scalar_mul, Rat.pow_succ]

private theorem root_of_scaled_power_split (A B : Matrix Rat) (n : Nat) (scale l u : Rat)
    (structureB : B = scalar scale*power A n)
    (sum : (trace B) = l+u) (product : det B = l*u) (different : l ≠ u) :
    ∃ r : Rat, scale*r^n = u := by
  let P := subtractScalar B l
  have singular : det P = 0 := by
    dsimp [P, det, subtractScalar] at *
    unfold trace at sum
    grind only
  have traceP : (trace P) = u-l := by
    dsimp [P, trace, subtractScalar] at *
    grind only
  have nonzero : (trace P) ≠ 0 := by rw [traceP]; grind only
  have commuteB : A*B = B*A := by
    rw [structureB]
    calc
      A*(scalar scale*power A n) = scalar scale*(A*power A n) := by
        rw [← mul_assoc, ← commutes_scalar A, mul_assoc]
      _ = (scalar scale*power A n)*A := by rw [commutes_power, mul_assoc]
  have commute : A*P = P*A := shifted_commutes A B l commuteB
  let r := (trace (A*P))/(trace P)
  have powerEq := power_mul_rankOne A P n r (mul_eq_scale_of_commutes_rankOne A P singular nonzero commute)
  have BP : B*P = scalar u*P := by
    dsimp [P]
    unfold trace at sum
    unfold det at product
    ext <;> simp only [subtractScalar, mul_eq, Matrix.product, scalar] <;> grind only
  rw [structureB, mul_assoc, powerEq, ← mul_assoc, scalar_mul] at BP
  have traces := congrArg Matrix.trace BP
  rw [trace_scalar_mul, trace_scalar_mul] at traces
  exact ⟨r, by grind only⟩


private theorem no_odd_proper_root_at_sixteenth (r : Rat) (n : Nat)
    (proper : 1 < n) (odd : n % 2 = 1) : r^n ≠ -1/16 := by
  intro eq
  have den := congrArg Rat.den eq
  rw [Rat.den_pow, show (-1/16 : Rat).den = 16 by decide +kernel] at den
  have largeDen : 2 ≤ r.den := by
    have positive := r.den_pos
    by_cases one : r.den = 1
    · simp [one] at den
    · omega
  have smallExponent : n < 5 := by
    by_cases small : n < 5
    · exact small
    have h : 5 ≤ n := by omega
    have lower := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) h)
      (Nat.pow_le_pow_left largeDen n)
    rw [den] at lower
    omega
  have three : n = 3 := by omega
  rw [three] at den
  have smallDen : r.den < 3 := by
    by_cases small : r.den < 3
    · exact small
    have h : 3 ≤ r.den := by omega
    have lower := Nat.pow_le_pow_left h 3
    rw [den] at lower
    omega
  have two : r.den = 2 := by omega
  rw [two] at den
  omega

private abbrev chosenMatrix := foldedBurauMatrix (1/16) 16

private theorem chosenMatrix_cons (c : Crossing 3) (w : BraidWord 3) :
    chosenMatrix (c::w) = crossingMatrix (1/16 : Rat) 16 (foldCrossing c)*chosenMatrix w :=
  foldedBurauMatrix_cons _ _ _ _

private theorem chosenMatrix_append (u v : BraidWord 3) :
    chosenMatrix (u++v) = chosenMatrix u*chosenMatrix v := by
  induction u with
  | nil => simp
  | cons c u ih =>
    rw [List.cons_append, chosenMatrix_cons, ih, chosenMatrix_cons, mul_assoc]

private theorem chosenMatrix_replicate (w : BraidWord 3) (n : Nat) :
    chosenMatrix (List.replicate n w).flatten = power (chosenMatrix w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, chosenMatrix_append, ih, power]

private def positiveTwist : BraidWord 3 := addPositiveFullTwists 1 []

private theorem chosenMatrix_twist (w : BraidWord 3) (m : Int) :
    chosenMatrix (addSignedFullTwists m w) = scalar ((1/16 : Rat)^(6*m))*chosenMatrix w := by
  have pos : chosenMatrix positiveTwist = scalar ((1/16 : Rat)^(6 : Int)) := by decide +kernel
  have neg : chosenMatrix (ArtinWord.inverseWord positiveTwist) =
      scalar ((1/16 : Rat)^(-6 : Int)) := by decide +kernel
  have nonzero : (1/16 : Rat) ≠ 0 := by decide +kernel
  cases m with
  | ofNat n =>
    induction n with
    | zero => simp [addSignedFullTwists, addPositiveFullTwists, Rat.zpow_zero, ← one_eq]
    | succ n ih =>
      change chosenMatrix (positiveTwist ++ addSignedFullTwists (Int.ofNat n) w) = _
      rw [chosenMatrix_append, pos, ih, ← mul_assoc, scalar_mul, ← Rat.zpow_add nonzero]
      rw [show Int.ofNat (n+1) = Int.ofNat n+1 by rfl]
      rw [show (6 : Int)+6*(Int.ofNat n) = 6*(Int.ofNat n+1) by omega]
  | negSucc n =>
    induction n with
    | zero =>
      change chosenMatrix (ArtinWord.inverseWord positiveTwist ++ w) = _
      rw [chosenMatrix_append, neg, show (6 : Int)*Int.negSucc 0 = -6 by decide]
    | succ n ih =>
      change chosenMatrix (ArtinWord.inverseWord positiveTwist ++
        addSignedFullTwists (Int.negSucc n) w) = _
      rw [chosenMatrix_append, neg, ih, ← mul_assoc, scalar_mul, ← Rat.zpow_add nonzero]
      rw [show (-6 : Int)+6*(Int.negSucc n) = 6*(Int.negSucc (n+1)) by omega]

private theorem det_mul (A B : Matrix Rat) : det (A*B) = det A*det B := by
  simp only [det, mul_eq, product]
  grind only

private theorem chosenMatrix_det (w : BraidWord 3) :
    det (chosenMatrix w) = (-1/16 : Rat)^writhe w := by
  have nonzero : (-1/16 : Rat) ≠ 0 := by decide +kernel
  induction w with
  | nil => decide +kernel
  | cons c w ih =>
    have step : det (crossingMatrix (1/16 : Rat) 16 (foldCrossing c)) =
        (-1/16 : Rat)^c.sign.exponent := by
      have sameSign : (foldCrossing c).sign = c.sign := rfl
      cases sign : c.sign <;> by_cases index : (foldCrossing c).index.val = 0 <;>
        simp only [crossingMatrix, index, ite_true, ite_false, sameSign, sign] <;> decide +kernel
    rw [chosenMatrix_cons, det_mul, step, ih, ← Rat.zpow_add nonzero]
    rfl

/-- At writhe one or minus one, the folded block of a signed full
twist of a proper power cannot have eigenvalues one and the determinant
of the block at parameter one-sixteenth. -/
theorem foldedBurauTrace_ne_of_signedProperPower_of_unitWrithe
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (mixed : let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
      wr = 1 ∨ wr = -1) :
    let u := addSignedFullTwists m (List.replicate n w).flatten
    foldedBurauTrace (1/16 : Rat) 16 u ≠ 1 + (-1/16 : Rat)^writhe u := by
  let u := addSignedFullTwists m (List.replicate n w).flatten
  let B := chosenMatrix u
  let A := chosenMatrix w
  let scale := (1/16 : Rat)^(6*m)
  let root := (-1/16 : Rat)^writhe u
  change writhe u = 1 ∨ writhe u = -1 at mixed
  change foldedBurauTrace (1/16 : Rat) 16 u ≠ 1+root
  intro traceEq
  have nOdd : n % 2 = 1 := by
    by_cases even : 2 ∣ n
    · have cast : (2 : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr even
      have total : (2 : Int) ∣ writhe u := by
        dsimp only [u]
        rw [writhe_signedFullTwist_replicate]
        exact Int.dvd_add (Int.dvd_trans cast (Int.dvd_mul_right (n : Int) (writhe w)))
          (by omega)
      omega
    · omega
  have sum : trace B = 1+root := by
    dsimp only [B, root]
    rw [foldedBurauMatrix_trace]
    exact traceEq
  have productB : det B = 1*root := by simpa only [Rat.one_mul, B, root] using chosenMatrix_det u
  have different : (1 : Rat) ≠ root := by
    dsimp only [root]
    rcases mixed with h | h <;> rw [h] <;> decide +kernel
  have matrixB : B = scalar scale * power A n := by
    dsimp only [B, u, A, scale]
    rw [chosenMatrix_twist, chosenMatrix_replicate]
  obtain ⟨v,hv⟩ := root_of_scaled_power_split A B n scale 1 root matrixB sum productB different
  obtain ⟨a,ha⟩ := root_of_scaled_power_split A B n scale root 1 matrixB
    (by rwa [Rat.add_comm]) (by rwa [Rat.mul_comm]) (Ne.symm different)
  have aNonzero : a ≠ 0 := by
    intro eq
    have zeroPower : (0 : Rat)^n = 0 := by
      cases n with
      | zero => omega
      | succ n => simp [Rat.pow_succ]
    rw [eq, zeroPower, Rat.mul_zero] at ha
    exact (by decide : (0 : Rat) ≠ 1) ha
  have ratio : (v*a⁻¹)^n = root := by
    rw [CommSemiring.mul_pow, ← Field.inv_pow]
    have inverse := Rat.mul_inv_cancel _ (show a^n ≠ 0 by grind only)
    grind only
  dsimp only [root] at ratio
  rcases mixed with h | h
  · rw [h, show (-1/16 : Rat)^(1 : Int) = -1/16 by decide +kernel] at ratio
    exact no_odd_proper_root_at_sixteenth _ n proper nOdd ratio
  · rw [h] at ratio
    have inverted := congrArg Inv.inv ratio
    rw [Field.inv_pow, show ((-1/16 : Rat)^(-1 : Int))⁻¹ = -1/16 by decide +kernel]
      at inverted
    exact no_odd_proper_root_at_sixteenth _ n proper nOdd inverted

/-- At writhe one or minus one, a unit-Jones signed full twist of a
proper power has a different standard trace from the three-crossing
unknot braid of that writhe. -/
theorem standardBurauTrace_ne_of_unitJones_signedProperPower_of_unitWrithe
    (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (mixed : let wr := writhe (addSignedFullTwists m (List.replicate n w).flatten)
      wr = 1 ∨ wr = -1) :
    standardBurauTrace (1/16 : Rat) 16 (addSignedFullTwists m (List.replicate n w).flatten) ≠ -241/16 := by
  let u := addSignedFullTwists m (List.replicate n w).flatten
  change writhe u = 1 ∨ writhe u = -1 at mixed
  change standardBurauTrace (1/16 : Rat) 16 u ≠ -241/16
  intro standard
  apply foldedBurauTrace_ne_of_signedProperPower_of_unitWrithe w m n proper mixed
  change foldedBurauTrace (1/16 : Rat) 16 u = 1+(-1/16 : Rat)^writhe u
  have eq := unitJones_trace_constraint 2 (by decide) u unit
  rw [show (2 : Rat)^(-4 : Int) = 1/16 by decide +kernel,
    show (2 : Rat)^(4 : Int) = 16 by decide +kernel, standard,
    show loopValue 2 = -17/4 by decide +kernel] at eq
  rcases mixed with h | h
  · rw [h, show (-1/16 : Rat)^(1 : Int) = -1/16 by decide +kernel]
    rw [h, show parity u = -1 by unfold parity; rw [h]; decide,
      show (2 : Rat)^(-2*1 : Int) = 1/4 by decide +kernel] at eq
    grind only
  · rw [h, show (-1/16 : Rat)^(-1 : Int) = -16 by decide +kernel]
    rw [h, show parity u = -1 by unfold parity; rw [h]; decide,
      show (2 : Rat)^(-2*(-1) : Int) = 4 by decide +kernel] at eq
    grind only

end Jones.TL₄
