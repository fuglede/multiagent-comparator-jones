import Proofs.FourStrandBurauDeterminant
import Proofs.FourStrandProperPowers
import Proofs.SparseGeometricEvaluation

/-!
The unknot determinant at writhe one bounds the degrees of both
standard seed trace coefficients. After substituting `t = u^5`, the
trace and reciprocal trace occupy different degree residues in `u`.
Their fifth powers cannot cancel at their leading degrees.
-/

namespace Jones.TL₄

open Lean.Grind SparseLaurent MatrixTraceDerivatives

private theorem evaluate_reindex (t : Rat) (ht : t ≠ 0) (p : Polynomial) (scale shift : Int) :
    evaluate t (reindex p scale shift) = t^shift * evaluate (t^scale) p := by
  induction p with
  | nil => exact (Rat.mul_zero _).symm
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    change (c : Rat)*t^(scale*e+shift)+evaluate t (reindex p scale shift) =
      t^shift*((c : Rat)*(t^scale)^e+evaluate (t^scale) p)
    rw [ih,Rat.zpow_add ht,GeometricEvaluation.zpow_mul_exp ht]
    grind only

private theorem evaluate_unknot_det_fifth (r : Rat) (nonzero : r ≠ 0) :
    (1+r^(5 : Int))*(1+r^(5 : Int)*r^(5 : Int))*r^(-5 : Int) =
      evaluate r [(-5,1),(0,1),(5,1),(10,1)] := by
  have inv : r^(5 : Int)*r^(-5 : Int) = 1 := by
    rw [← Rat.zpow_add nonzero,show (5 : Int) + (-5) = 0 by decide,Rat.zpow_zero]
  have double : r^(5 : Int)*r^(5 : Int) = r^(10 : Int) := (Rat.zpow_add nonzero 5 5).symm
  change (1+r^(5 : Int))*(1+r^(5 : Int)*r^(5 : Int))*r^(-5 : Int) =
    (1 : Rat)*r^(-5 : Int)+((1 : Rat)*r^(0 : Int)+((1 : Rat)*r^(5 : Int)+((1 : Rat)*r^(10 : Int)+0)))
  simp only [Rat.one_mul,Rat.zpow_zero,Rat.add_zero,← double]
  generalize r^(5 : Int) = x at inv ⊢
  generalize r^(-5 : Int) = y at inv ⊢
  grind only

private theorem standardTrace_twiceNegative (t : Rat) (ht : t ≠ 0) (w : BraidWord 3) :
    standardBurauTrace t t⁻¹ (addSignedFullTwists (-2) w) = t^(-8 : Int)*standardBurauTrace t t⁻¹ w := by
  have ev := (evaluate_fullTwistTracePolynomials t ht w (-2)).1
  rw [evaluate_standardTracePolynomial t ht,evaluate_standardTracePolynomial t ht] at ev
  exact ev

private theorem normalized_fifthDeterminant (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    let p := standardTracePolynomial w
    fifthDeterminant (ofPolynomial (reindex p 5 (-8))) (-ofPolynomial (reindex p (-5) 9)) (-monomial 1) =
      ofPolynomial [(-5,1),(0,1),(5,1),(10,1)] := by
  let p := standardTracePolynomial w
  let power := (List.replicate 5 w).flatten
  let full := addSignedFullTwists (-2) power
  let a := ofPolynomial (reindex p 5 (-8))
  let b := -ofPolynomial (reindex p (-5) 9)
  let d := -monomial 1
  have wfull : writhe full = 1 := by
    change writhe (addSignedFullTwists (-2) (List.replicate 5 w).flatten) = 1
    rw [writhe_signedFullTwist_replicate,wr]
    rfl
  have wpower : writhe power = 25 := by
    have hw := writhe_signedFullTwist_replicate w 0 5
    change writhe power = _ at hw
    rw [hw,wr]
    rfl
  apply ext_value_of_positive
  intro u positive
  let r := u.val
  let t := r^5
  let q := r^(-8 : Int)
  have tpos : 0 < t := Rat.zpow_pos (n := 5) positive
  have tipos : 0 < t⁻¹ := by
    rw [← Field.zpow_neg_one t]
    exact Rat.zpow_pos tpos
  have ht := Rat.ne_of_gt tpos
  have hti := Rat.ne_of_gt tipos
  have regular : t ≠ -1 := by grind
  have tPower (n : Int) : t^n = r^(5*n) := GeometricEvaluation.zpow_mul_exp u.property 5 n
  have qPower (n : Nat) : q^n = r^(-8*(n : Int)) := GeometricEvaluation.zpow_mul_exp u.property (-8) n
  have invTPower (n : Int) : (t⁻¹)^n = r^(-5*n) := by
    rw [← Field.zpow_neg_one t, GeometricEvaluation.zpow_mul_exp ht, tPower]
    congr 1
    omega
  have oddPower (n : Nat) (odd : (-1 : Rat)^n = -1) : (-t)^(n : Int) = -r^(5*(n : Int)) := by
    rw [Rat.zpow_natCast,show -t = (-1 : Rat)*t by grind only,CommSemiring.mul_pow,odd,
      ← Rat.zpow_natCast t,tPower]
    grind only
  have dPower : (-t)^writhe power = -r^(125 : Int) := by
    rw [wpower]
    exact oddPower 25 (by decide +kernel)
  have dSeed : (-t)^writhe w = -r^(25 : Int) := by
    rw [wr]
    exact oddPower 5 (by decide +kernel)
  have dFull : (-t)^writhe full = -r^(5 : Int) := by rw [wfull,Rat.zpow_one]; rfl
  have aEval : a.val u = q*standardBurauTrace t t⁻¹ w := by
    change evaluate r (reindex p 5 (-8)) = _
    rw [evaluate_reindex r u.property]
    exact congrArg (fun z : Rat => q*z) (evaluate_standardTracePolynomial t ht w)
  have bEval : b.val u = q^2*standardBurauSecondCoefficient t t⁻¹ w := by
    change -evaluate r (reindex p (-5) 9) = _
    rw [evaluate_reindex r u.property,show r^(-5 : Int) = t⁻¹ from
      (invTPower 1).symm.trans (Rat.zpow_one _),evaluate_standardTracePolynomial t⁻¹ hti,
      Rat.inv_inv,standardBurauSecondCoefficient_reciprocal t ht regular,qPower,dSeed]
    change -(r^(9 : Int)*standardBurauTrace t⁻¹ t w) =
      r^(-16 : Int)*(-r^(25 : Int)*standardBurauTrace t⁻¹ t w)
    have exponents : r^(-16 : Int)*r^(25 : Int) = r^(9 : Int) := (Rat.zpow_add u.property (-16) 25).symm
    grind only
  have dEval : d.val u = q^3*(-t)^writhe w := by
    change -(monomial 1).val u = _
    rw [monomial_value,qPower,dSeed]
    change -(r^(1 : Int)) = r^(-24 : Int)*(-r^(25 : Int))
    rw [Ring.mul_neg,← Rat.zpow_add u.property]
    rfl
  have tr : standardBurauTrace t t⁻¹ full = q^5*standardBurauTrace t t⁻¹ power := by
    rw [standardTrace_twiceNegative t ht power,tPower,qPower]
    rfl
  have second : standardBurauSecondCoefficient t t⁻¹ full =
      q^10*standardBurauSecondCoefficient t t⁻¹ power := by
    rw [standardBurauSecondCoefficient_reciprocal t ht regular,
      standardBurauSecondCoefficient_reciprocal t ht regular, dFull,dPower,qPower]
    have invTrace := standardTrace_twiceNegative t⁻¹ hti power
    rw [Rat.inv_inv,invTPower] at invTrace
    rw [invTrace]
    change (-r^(5 : Int))*(r^(40 : Int)*standardBurauTrace t⁻¹ t power) =
      r^(-80 : Int)*(-r^(125 : Int)*standardBurauTrace t⁻¹ t power)
    have left := (Rat.zpow_add u.property (5 : Int) 40).symm
    have right := (Rat.zpow_add u.property (-80 : Int) 125).symm
    change r^(5 : Int)*r^(40 : Int) = r^(45 : Int) at left
    change r^(-80 : Int)*r^(125 : Int) = r^(45 : Int) at right
    grind only
  have det : (-t)^writhe full = q^15*(-t)^writhe power := by
    rw [dFull,dPower,qPower]
    change -(r^(5 : Int)) = r^(-120 : Int)*(-r^(125 : Int))
    rw [Ring.mul_neg,← Rat.zpow_add u.property]
    rfl
  have determinant := unitJones_burauDeterminant_of_small_writhe t ht regular full knot unit
    (by omega) (by omega)
  have characteristic : standardBurauDeterminantOfOneSub t t⁻¹ full =
      1-standardBurauTrace t t⁻¹ full+standardBurauSecondCoefficient t t⁻¹ full-(-t)^writhe full := by
    rw [standardBurauDeterminantOfOneSub,standardBurauCharacteristicValue_reciprocal t ht regular,
      standardBurauSecondCoefficient_reciprocal t ht regular]
    grind only
  rw [characteristic,tr,second,det,standardBurau_fifthDeterminant t ht w q,wfull] at determinant
  change (fifthDeterminant a b d).val u = evaluate r [(-5,1),(0,1),(5,1),(10,1)]
  have valOne : (1 : Laurent).val u = (1 : Rat) := rfl
  have valFive : (5 : Laurent).val u = (5 : Rat) := rfl
  simp only [fifthDeterminant,fifthPowerSum,add_value,sub_value,mul_value,pow_value,valOne,valFive]
    at determinant ⊢
  rw [aEval,bEval,dEval]
  rw [determinant]
  change (1+t)*(1+t*t)*t^(-1 : Int) = _
  rw [tPower]
  exact evaluate_unknot_det_fifth r u.property

/-- The standard Burau trace of every writhe-five seed of a normalized
writhe-one unit-Jones knot is exactly `-t^2`. -/
theorem normalized_fifthPower_seed_standardTrace (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    coefficient (standardTracePolynomial w) = coefficient [(2,-1)] :=
  coefficient_of_fifthDeterminant_eq _ (normalized_fifthDeterminant w wr knot unit)

/-- The standard Burau characteristic polynomial of a writhe-five
seed in a normalized unit-Jones fifth power factors as
`(x + t^2) * (x^2 + t^3)`. -/
theorem normalized_fifthPower_seed_characteristicValue
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient)
    (t : Rat) (ht : t ≠ 0) (regular : t ≠ -1) (x : Rat) :
    standardBurauCharacteristicValue t t⁻¹ w x = (x+t^2)*(x^2+t^3) := by
  have coefficients := normalized_fifthPower_seed_standardTrace w wr knot unit
  have trace (v : Rat) (hv : v ≠ 0) : standardBurauTrace v v⁻¹ w = -v^2 := by
    rw [← evaluate_standardTracePolynomial v hv, evaluate_congr v (congrFun coefficients)]
    change ((-1 : Rat)*v^(2 : Int)+0) = -v^2
    have exp : v^(2 : Int) = v^(2 : Nat) := Rat.zpow_natCast v 2
    rw [exp]
    grind only
  have hti : t⁻¹ ≠ 0 := by
    intro zero
    have inverse := Rat.mul_inv_cancel t ht
    rw [zero,Rat.mul_zero] at inverse
    exact (by decide : (0 : Rat) ≠ 1) inverse
  have reciprocal := trace t⁻¹ hti
  rw [Rat.inv_inv] at reciprocal
  have det : (-t)^writhe w = -t^5 := by
    rw [wr,show (5 : Int) = ((5 : Nat) : Int) by rfl,Rat.zpow_natCast,
      show -t = (-1 : Rat)*t by grind only,CommSemiring.mul_pow,
      show (-1 : Rat)^5 = -1 by decide +kernel]
    grind only
  have mixed : t^5*(t⁻¹)^2 = t^3 := by
    rw [← Field.zpow_neg_one t,← Rat.zpow_natCast (t^(-1 : Int)) 2,
      GeometricEvaluation.zpow_mul_exp ht]
    change t^(5 : Int)*t^(-2 : Int) = t^(3 : Int)
    rw [← Rat.zpow_add ht,show (5 : Int)+(-2) = 3 by decide]
  have high : t^2*t^3 = t^5 := by
    change t^(2 : Int)*t^(3 : Int) = t^(5 : Int)
    rw [← Rat.zpow_add ht,show (2 : Int)+3 = 5 by decide]
  rw [standardBurauCharacteristicValue_reciprocal t ht regular,trace t ht,reciprocal,det]
  grind only

end Jones.TL₄
