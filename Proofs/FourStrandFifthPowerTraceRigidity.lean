import Proofs.FourStrandBurauDeterminant
import Proofs.FourStrandFifthPowerUnknot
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
attribute [local instance] Lean.Grind.Ring.intCast

/-- Evaluation after an affine change of Laurent degrees. -/
theorem evaluate_reindex (t : Rat) (ht : t ≠ 0) (p : Polynomial) (scale shift : Int) :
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

private theorem normalized_seed_characteristicCoefficients
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient)
    (t : Rat) (ht : t ≠ 0) (regular : t ≠ -1) :
    standardBurauTrace t t⁻¹ w = -t^2 ∧
      standardBurauSecondCoefficient t t⁻¹ w = t^3 ∧ (-t)^writhe w = -t^5 := by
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
  refine ⟨trace t ht, ?_, det⟩
  rw [standardBurauSecondCoefficient_reciprocal t ht regular,reciprocal,det]
  grind only

/-- The standard Burau characteristic polynomial of a writhe-five
seed in a normalized unit-Jones fifth power factors as
`(x + t^2) * (x^2 + t^3)`. -/
theorem normalized_fifthPower_seed_characteristicValue
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient)
    (t : Rat) (ht : t ≠ 0) (regular : t ≠ -1) (x : Rat) :
    standardBurauCharacteristicValue t t⁻¹ w x = (x+t^2)*(x^2+t^3) := by
  obtain ⟨trace,second,det⟩ := normalized_seed_characteristicCoefficients w wr knot unit t ht regular
  rw [standardBurauCharacteristicValue_reciprocal t ht regular,
    ← standardBurauSecondCoefficient_reciprocal t ht regular,trace,second,det]
  grind only

private theorem normalized_standard_fifthPower_trace
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    coefficient (standardTracePolynomial (List.replicate 5 w).flatten) = coefficient [(10,-1)] := by
  apply coefficient_eq_of_positive_evaluations
  intro t positive
  have ht := Rat.ne_of_gt positive
  have regular : t ≠ -1 := by grind
  obtain ⟨trace,second,det⟩ := normalized_seed_characteristicCoefficients w wr knot unit t ht regular
  rw [evaluate_standardTracePolynomial t ht, standardBurauTrace_five t ht,trace,second,det]
  change fifthPowerSum (-(t^2)) (t^3) (-(t^5)) = (-1 : Rat)*t^(10 : Int)+0
  have exp : t^(10 : Int) = t^(10 : Nat) := Rat.zpow_natCast t 10
  rw [exp]
  simp only [fifthPowerSum]
  grind only

private theorem normalized_folded_fifthPower_trace
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    coefficient (foldedTracePolynomial (List.replicate 5 w).flatten) = coefficient [(10,-1),(15,1)] := by
  let power := (List.replicate 5 w).flatten
  have wfull : writhe (addSignedFullTwists (-2) power) = 1 := by
    change writhe (addSignedFullTwists (-2) (List.replicate 5 w).flatten) = 1
    rw [writhe_signedFullTwist_replicate,wr]
    rfl
  have standard := normalized_standard_fifthPower_trace w wr knot unit
  change coefficient (standardTracePolynomial power) = _ at standard
  funext e
  have curve := unitJones_signedFullTwist_trace_coefficient power (-2) (e-12) knot unit
  change coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] (e-12)+
    coefficient (standardTracePolynomial power) (e-12-4*(-2)+1)+
    coefficient (standardTracePolynomial power) (e-12-4*(-2))+
    coefficient (standardTracePolynomial power) (e-12-4*(-2)-1)+
    coefficient (foldedTracePolynomial power) (e-12-6*(-2)) =
      (if e-12 = -((writhe (addSignedFullTwists (-2) power)+1)/2) then 1 else 0)+
      (if e-12 = 1-((writhe (addSignedFullTwists (-2) power)+1)/2) then 1 else 0) at curve
  rw [wfull,standard,show e-12-6*(-2) = e by omega] at curve
  change coefficient (foldedTracePolynomial power) e = coefficient [(10,-1),(15,1)] e
  simp only [coefficient,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,
    show e-12 = -2 ↔ e = 10 by omega,
    show e-12 = -1 ↔ e = 11 by omega,
    show e-12 = 0 ↔ e = 12 by omega,
    show e-12 = 1 ↔ e = 13 by omega,
    show e-12 = 2 ↔ e = 14 by omega,
    show e-12-4*(-2)+1 = 10 ↔ e = 13 by omega,
    show e-12-4*(-2) = 10 ↔ e = 14 by omega,
    show e-12-4*(-2)-1 = 10 ↔ e = 15 by omega,
    show e-12 = -(((1 : Int)+1)/2) ↔ e = 11 by omega,
    show e-12 = 1-(((1 : Int)+1)/2) ↔ e = 12 by omega] at curve ⊢
  omega

private theorem folded_seed_upper_degree (x : Laurent)
    (eq : x^5+5*(x^3*monomial 5)+5*(x*(monomial 5)^2) = ofPolynomial [(10,-1),(15,1)]) :
    DegreeLE x 3 ∧ laurentCoefficient x 3 = 1 := by
  have d : DegreeLE (monomial 5) 5 := degreeLE_ofPolynomial (by decide +kernel)
  have norm : DegreeLE (ofPolynomial [(10,-1),(15,1)]) 15 := degreeLE_ofPolynomial (by decide +kernel)
  have boundary (k : Int) (hk : 3 ≤ k) (p : DegreeLE x k) :
      (laurentCoefficient x k)^5 = laurentCoefficient (ofPolynomial [(10,-1),(15,1)]) (5*k) := by
    have mixed1 := ((p.pow 3).mul d).int_mul 5
    have mixed2 := (p.mul (d.pow 2)).int_mul 5
    change DegreeLE (5*(x^3*monomial 5)) (3*k+5) at mixed1
    change DegreeLE (5*(x*(monomial 5)^2)) (k+2*5) at mixed2
    have main : laurentCoefficient (x^5) (5*k) = (laurentCoefficient x k)^5 :=
      laurentCoefficient_pow_at_degree p 5
    have identity := congrArg (fun y => laurentCoefficient y (5*k)) eq
    rw [laurentCoefficient_add,laurentCoefficient_add,main,
      mixed1 _ (by change 3*k+5 < 5*k; omega),mixed2 _ (by change k+2*5 < 5*k; omega),
      Int.add_zero,Int.add_zero] at identity
    exact identity
  have bound : DegreeLE x 3 := by
    intro e high
    apply Classical.byContradiction
    intro nonzero
    obtain ⟨k,large,top,upper⟩ := exists_highest_degree nonzero
    have fifth := boundary k (by omega) upper
    rw [norm _ (by omega)] at fifth
    exact Int.pow_ne_zero top fifth
  have fifth := boundary 3 (by decide) bound
  have last : laurentCoefficient (ofPolynomial [(10,-1),(15,1)]) (5*3) = 1 := by
    rw [laurentCoefficient_ofPolynomial]
    decide +kernel
  rw [last] at fifth
  let c := laurentCoefficient x 3
  change c^5 = 1 at fifth
  have divides : c ∣ (1 : Int) := ⟨c^4,by rw [← Int.pow_succ',fifth]⟩
  have unit := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr divides)
  have possible : c = 1 ∨ c = -1 := by omega
  refine ⟨bound, ?_⟩
  change c = 1
  rcases possible with h | h
  · exact h
  · rw [h] at fifth
    exact ((by decide : (-1 : Int)^5 ≠ 1) fifth).elim

/-- The folded Burau trace of every writhe-five seed of a normalized
writhe-one unit-Jones knot is exactly `t^3 - t^2`. -/
theorem normalized_fifthPower_seed_foldedTrace
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    coefficient (foldedTracePolynomial w) = coefficient [(2,-1),(3,1)] := by
  let x := ofPolynomial (foldedTracePolynomial w)
  have trace := normalized_folded_fifthPower_trace w wr knot unit
  have evaluated : ofPolynomial (foldedTracePolynomial (List.replicate 5 w).flatten) =
      ofPolynomial [(10,-1),(15,1)] := by
    apply ext_value
    intro t
    exact evaluate_congr t.val (congrFun trace)
  have recurrence := foldedTracePolynomial_five_eq w
  change ofPolynomial (foldedTracePolynomial (List.replicate 5 w).flatten) =
    x^5-5*(x^3*((Int.cast (parity w) : Laurent)*monomial (writhe w)))+
      5*(x*((Int.cast (parity w) : Laurent)*monomial (writhe w))^2) at recurrence
  have hparity : parity w = -1 := by simp [parity,wr]
  rw [hparity,wr,evaluated] at recurrence
  have exactPower : x^5+5*(x^3*monomial 5)+5*(x*(monomial 5)^2) = ofPolynomial [(10,-1),(15,1)] := by
    rw [recurrence]
    grind only
  obtain ⟨upper,leading⟩ := folded_seed_upper_degree x exactPower
  change DegreeLE (ofPolynomial (foldedTracePolynomial w)) 3 at upper
  change laurentCoefficient (ofPolynomial (foldedTracePolynomial w)) 3 = 1 at leading
  rw [laurentCoefficient_ofPolynomial] at leading
  have above (e : Int) (he : 3 < e) : coefficient (foldedTracePolynomial w) e = 0 := by
    have value := upper e he
    rw [laurentCoefficient_ofPolynomial] at value
    exact value
  have reflect (e : Int) : coefficient (foldedTracePolynomial w) (5-e) =
      -coefficient (foldedTracePolynomial w) e := by
    simpa only [wr] using foldedTracePolynomial_coefficient_at_reflection w e (by rw [wr]; decide)
  have low : coefficient (foldedTracePolynomial w) 2 = -1 := by
    have value := reflect 3
    rw [leading] at value
    exact value
  funext e
  have target : coefficient [(2,-1),(3,1)] e = (if e = 2 then -1 else 0)+(if e = 3 then 1 else 0) := by
    simp [coefficient]
  rw [target]
  by_cases two : e = 2
  · simpa [two] using low
  by_cases three : e = 3
  · simpa [three] using leading
  simp only [two,three,↓reduceIte,Int.add_zero]
  by_cases high : 3 < e
  · exact above e high
  · have reflected := reflect e
    rw [above (5-e) (by omega)] at reflected
    omega

private theorem same_jones_of_traces (u v : BraidWord 3) (wr : writhe u = writhe v)
    (standard : coefficient (standardTracePolynomial u) = coefficient (standardTracePolynomial v))
    (folded : coefficient (foldedTracePolynomial u) = coefficient (foldedTracePolynomial v)) :
    jonesCoefficient ⟨3,u⟩ = jonesCoefficient ⟨3,v⟩ := by
  have coefficients : coefficient (ExactEvaluator.referencePolynomial ⟨3,u⟩) =
      coefficient (ExactEvaluator.referencePolynomial ⟨3,v⟩) := by
    apply coefficient_eq_of_evaluations
    intro a ha
    let t := a^(-4 : Int)
    have ht : t ≠ 0 := by
      intro zero
      have inverse := Rat.zpow_add ha (-4) 4
      change a^((-4 : Int)+4) = t*a^(4 : Int) at inverse
      rw [zero,Rat.zero_mul,show (-4 : Int)+4 = 0 by decide,Rat.zpow_zero] at inverse
      exact (by decide : (1 : Rat) ≠ 0) inverse
    have inv : t⁻¹ = a^(4 : Int) := by
      change (a^(-4 : Int))⁻¹ = a^(4 : Int)
      rw [← Rat.zpow_neg]
      rfl
    have s := evaluate_congr t (congrFun standard)
    have f := evaluate_congr t (congrFun folded)
    rw [evaluate_standardTracePolynomial t ht,evaluate_standardTracePolynomial t ht,inv] at s
    rw [evaluate_foldedTracePolynomial t ht,evaluate_foldedTracePolynomial t ht,inv] at f
    have one := evaluate_jones_burau a ha u
    have two := evaluate_jones_burau a ha v
    change _ = _ * _ * (_ + _ * standardBurauTrace t (a^(4 : Int)) u +
      foldedBurauTrace t (a^(4 : Int)) u) at one
    rw [s,f,wr,show parity u = parity v by simp [parity,wr]] at one
    have loop : loopValue a ≠ 0 := by
      intro zero
      have positive := traceWeight_pos a ha
      rw [zero,show (0 : Rat)^2-1 = -1 by decide +kernel] at positive
      exact (by decide : ¬ (0 : Rat) < -1) positive
    have equal := one.trans two.symm
    have vanishes : loopValue a * (evaluate a (ExactEvaluator.referencePolynomial ⟨3,u⟩) -
        evaluate a (ExactEvaluator.referencePolynomial ⟨3,v⟩)) = 0 := by grind only
    have difference := (Rat.mul_eq_zero.mp vanishes).resolve_left loop
    grind only
  funext e
  rw [← ExactEvaluator.referencePolynomial_correct ⟨3,u⟩ e,
    ← ExactEvaluator.referencePolynomial_correct ⟨3,v⟩ e,coefficients]

private def positiveTrefoilWord : BraidWord 1 :=
  [⟨0,.positive⟩,⟨0,.positive⟩,⟨0,.positive⟩]

private theorem exampleSeed_trefoil : MarkovEquivalent ⟨3,fifthPowerExampleSeed⟩ ⟨1,positiveTrefoilWord⟩ := by
  let a : Crossing 2 := ⟨0,.positive⟩
  let b : Crossing 2 := ⟨1,.positive⟩
  have right : MarkovEquivalent ⟨3,fifthPowerExampleSeed⟩ ⟨2,[a,b,a,b]⟩ :=
    (MarkovEquivalent.step (.stabilize [a,b,a,b] .positive)).symm
  have artin : BraidStep [a,b,a,b] [b,a,b,b] :=
    BraidStep.context [] [b] (BraidStep.braid 0 1 (by decide))
  have cycle : MarkovEquivalent ⟨2,[b,a,b,b]⟩ ⟨2,[b,b,b,a]⟩ := .step (.cycle [b,a] [b,b])
  exact right.trans ((MarkovEquivalent.step (.artin artin)).trans
    (cycle.trans (LeftDestabilization.left_stabilization positiveTrefoilWord .positive)))

/-- The seed of any normalized writhe-one unit-Jones fifth power has
Jones coefficients equal to the positive trefoil closure. -/
theorem normalized_fifthPower_seed_jones_trefoil
    (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    jonesCoefficient ⟨3,w⟩ = jonesCoefficient ⟨1,List.replicate 3 ⟨0,.positive⟩⟩ := by
  have traces := fifthPowerExampleSeed_traces
  have standard := normalized_fifthPower_seed_standardTrace w wr knot unit
  have folded := normalized_fifthPower_seed_foldedTrace w wr knot unit
  rw [← traces.1] at standard
  rw [← traces.2] at folded
  exact (same_jones_of_traces w fifthPowerExampleSeed wr standard folded).trans
    (jonesCoefficient_markov exampleSeed_trefoil)

private theorem same_trace_of_five (u v : BraidWord 3) (wr : writhe u = writhe v)
    (standard : coefficient (standardTracePolynomial u) = coefficient (standardTracePolynomial v))
    (folded : coefficient (foldedTracePolynomial u) = coefficient (foldedTracePolynomial v)) :
    let p := (List.replicate 5 u).flatten
    let q := (List.replicate 5 v).flatten
    coefficient (standardTracePolynomial p) = coefficient (standardTracePolynomial q) ∧
      coefficient (foldedTracePolynomial p) = coefficient (foldedTracePolynomial q) := by
  constructor
  · apply coefficient_eq_of_positive_evaluations
    intro t pos
    have ht := Rat.ne_of_gt pos
    have regular : t ≠ -1 := by grind
    have hti : t⁻¹ ≠ 0 := by
      rw [← Field.zpow_neg_one t]
      exact Rat.ne_of_gt (Rat.zpow_pos pos)
    have base := evaluate_congr t (congrFun standard)
    have dual := evaluate_congr t⁻¹ (congrFun standard)
    rw [evaluate_standardTracePolynomial t ht,evaluate_standardTracePolynomial t ht] at base
    rw [evaluate_standardTracePolynomial t⁻¹ hti,evaluate_standardTracePolynomial t⁻¹ hti,
      Rat.inv_inv] at dual
    rw [evaluate_standardTracePolynomial t ht,evaluate_standardTracePolynomial t ht,
      standardBurauTrace_five t ht,standardBurauTrace_five t ht,
      standardBurauSecondCoefficient_reciprocal t ht regular,
      standardBurauSecondCoefficient_reciprocal t ht regular,base,dual,wr]
  · have seed : ofPolynomial (foldedTracePolynomial u) = ofPolynomial (foldedTracePolynomial v) := by
      apply ext_value
      intro t
      exact evaluate_congr t.val (congrFun folded)
    have parityEq : parity u = parity v := by simp [parity,wr]
    have power : ofPolynomial (foldedTracePolynomial (List.replicate 5 u).flatten) =
        ofPolynomial (foldedTracePolynomial (List.replicate 5 v).flatten) := by
      rw [foldedTracePolynomial_five_eq u,foldedTracePolynomial_five_eq v,seed,wr,parityEq]
    exact (laurentCoefficient_ofPolynomial _).symm.trans
      ((congrArg laurentCoefficient power).trans (laurentCoefficient_ofPolynomial _))

private theorem same_jones_of_twiceNegative_five (u v : BraidWord 3) (wr : writhe u = writhe v)
    (standard : coefficient (standardTracePolynomial u) = coefficient (standardTracePolynomial v))
    (folded : coefficient (foldedTracePolynomial u) = coefficient (foldedTracePolynomial v)) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 u).flatten⟩ =
      jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  obtain ⟨s,f⟩ := same_trace_of_five u v wr standard folded
  apply same_jones_of_traces
  · rw [writhe_signedFullTwist_replicate,writhe_signedFullTwist_replicate,wr]
  · apply coefficient_eq_of_evaluations
    intro t ht
    rw [(evaluate_fullTwistTracePolynomials t ht _ (-2)).1,
      (evaluate_fullTwistTracePolynomials t ht _ (-2)).1,evaluate_congr t (congrFun s)]
  · apply coefficient_eq_of_evaluations
    intro t ht
    rw [(evaluate_fullTwistTracePolynomials t ht _ (-2)).2,
      (evaluate_fullTwistTracePolynomials t ht _ (-2)).2,evaluate_congr t (congrFun f)]

/-- The two exact seed trace identities imply unit Jones polynomial
for the normalized writhe-one fifth power. -/
theorem normalized_fifthPower_unitJones_of_seed_traces (w : BraidWord 3) (wr : writhe w = 5)
    (s : coefficient (standardTracePolynomial w) = coefficient [(2,-1)])
    (f : coefficient (foldedTracePolynomial w) = coefficient [(2,-1),(3,1)]) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient := by
  rw [← fifthPowerExampleSeed_traces.1] at s
  rw [← fifthPowerExampleSeed_traces.2] at f
  exact (same_jones_of_twiceNegative_five w fifthPowerExampleSeed wr s f).trans
    (jonesCoefficient_eq_one_of_isUnknot fifthPowerExample_isUnknot)

/-- For a normalized writhe-one four-strand fifth power with knot
closure, the unit Jones condition is equivalent to the two exact seed
trace formulas. -/
theorem normalized_fifthPower_unitJones_iff_seed_traces (w : BraidWord 3) (wr : writhe w = 5)
    (knot : IsKnot ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient ↔
    coefficient (standardTracePolynomial w) = coefficient [(2,-1)] ∧
      coefficient (foldedTracePolynomial w) = coefficient [(2,-1),(3,1)] := by
  constructor
  · intro unit
    exact ⟨normalized_fifthPower_seed_standardTrace w wr knot unit,
      normalized_fifthPower_seed_foldedTrace w wr knot unit⟩
  · rintro ⟨s,f⟩
    exact normalized_fifthPower_unitJones_of_seed_traces w wr s f

end Jones.TL₄
