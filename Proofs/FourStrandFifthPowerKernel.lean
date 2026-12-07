import Proofs.FourStrandFoldKernel
import Proofs.FourStrandFoldedSeedNormalForm

/-!
Any unit-Jones normalized fifth-power seed can be conjugated to a
product of a folding-kernel element and the known unknot seed.
On that coset the folded trace is fixed, leaving the standard trace
as the exact unit-Jones condition.
-/

namespace Jones.TL₄

open SparseLaurent
open ArtinWord (ofWord Cyclic mul_assoc inv_mul mul_one one_mul)

/-- The known five-crossing seed with the indicated writhe sign. -/
def fifthPowerReferenceSeed : Sign → BraidWord 3
  | .positive => fifthPowerExampleSeed
  | .negative => fifthPowerExampleSeed.map Crossing.mirror

private theorem reference_writhe (s : Sign) : writhe (fifthPowerReferenceSeed s) = 5*s.exponent := by
  cases s <;> rfl

private theorem reference_traces (s : Sign) :
    coefficient (standardTracePolynomial (fifthPowerReferenceSeed s)) = coefficient [(2*s.exponent,-1)] ∧
      coefficient (foldedTracePolynomial (fifthPowerReferenceSeed s)) =
        coefficient [(2*s.exponent,-1),(3*s.exponent,1)] := by
  cases s
  · exact ⟨congrArg coefficient fifthPowerExampleSeed_traces.1,congrArg coefficient fifthPowerExampleSeed_traces.2⟩
  · have standard : standardTracePolynomial (fifthPowerReferenceSeed .negative) = [(-2,-1)] := by decide +kernel
    have folded : foldedTracePolynomial (fifthPowerReferenceSeed .negative) = [(-3,1),(-2,-1)] := by decide +kernel
    refine ⟨congrArg coefficient standard,?_⟩
    rw [folded]
    funext e
    change (if e = -3 then 1 else 0)+((if e = -2 then -1 else 0)+0) =
      (if e = -2 then -1 else 0)+((if e = -3 then 1 else 0)+0)
    omega

private theorem reference_unit (s : Sign) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 (fifthPowerReferenceSeed s)).flatten⟩ =
      oneCoefficient :=
  (normalized_fifthPower_unitJones_iff_seed_traces_signed s (fifthPowerReferenceSeed s) (reference_writhe s)).mpr
    (reference_traces s)

/-- The normalized fifth power of either signed reference seed is the unknot. -/
theorem fifthPowerReferenceSeed_isUnknot (s : Sign) :
    IsUnknot ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 (fifthPowerReferenceSeed s)).flatten⟩ :=
  signedFifthPower_isUnknot_of_shortSeed s (fifthPowerReferenceSeed s) (reference_writhe s)
    (by cases s <;> decide +kernel) (isKnot_of_unitJones (reference_unit s)) (reference_unit s)

/-- A conjugation correction of the reference seed gives another
normalized fifth power with unknot closure. -/
theorem normalized_fifthPower_isUnknot_of_twisted_factor
    (s : Sign) (v : BraidWord 3) (q : ArtinWord 3)
    (factor : ofWord v = (q*ArtinWord.conjugate (ofWord (fifthPowerReferenceSeed s)) q⁻¹)*
      ofWord (fifthPowerReferenceSeed s)) :
    IsUnknot ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 v).flatten⟩ := by
  let r := ofWord (fifthPowerReferenceSeed s)
  have exactConjugate : ofWord v = ArtinWord.conjugate q r := by
    change ofWord v = (q*r)*q⁻¹
    rw [factor]
    change (q*((r*q⁻¹)*r⁻¹)) * r = (q*r)*q⁻¹
    rw [mul_assoc q, mul_assoc (r*q⁻¹),ArtinWord.inv_mul,mul_one,← mul_assoc]
  have cycle : Cyclic (ofWord v) r := Cyclic.of_intertwiner (q := q)
    (by rw [exactConjugate,ArtinWord.conjugate_mul_self])
  exact (signedFullTwist_power_markov_of_cyclic cycle (-2*s.exponent) 5).trans
    (fifthPowerReferenceSeed_isUnknot s)

private theorem writhe_foldArtin (w : BraidWord 3) :
    BurauNormalForm.writhe (foldArtin (ofWord w)) = writhe w := by
  rw [foldArtin_ofWord,BurauNormalForm.writhe_ofWord]
  change ((w.map foldCrossing).map fun c => c.sign.exponent).sum = (w.map fun c => c.sign.exponent).sum
  simp [List.map_map,Function.comp_def,foldCrossing]

private theorem same_fold_traces {u v : BraidWord 3} (h : foldArtin (ofWord u) = foldArtin (ofWord v)) :
    coefficient (foldedTracePolynomial u) = coefficient (foldedTracePolynomial v) := by
  apply coefficient_eq_of_evaluations
  intro t ht
  rw [evaluate_foldedTracePolynomial t ht,evaluate_foldedTracePolynomial t ht,
    foldedBurauTrace_eq_threeStrand_trace t t⁻¹ (Rat.mul_inv_cancel _ ht),
    foldedBurauTrace_eq_threeStrand_trace t t⁻¹ (Rat.mul_inv_cancel _ ht),
    ← foldArtin_ofWord,← foldArtin_ofWord,h]

/-- On the reference seed coset of the folding kernel, unit Jones for
the normalized fifth power is equivalent to the standard seed trace
being the one monomial of degree `2*s`. -/
theorem normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    (s : Sign) (v : BraidWord 3) {k : ArtinWord 3} (hk : GeneratedFoldKernel k)
    (factor : ofWord v = k*ofWord (fifthPowerReferenceSeed s)) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 v).flatten⟩ = oneCoefficient ↔
      coefficient (standardTracePolynomial v) = coefficient [(2*s.exponent,-1)] := by
  have sameFold : foldArtin (ofWord v) = foldArtin (ofWord (fifthPowerReferenceSeed s)) := by
    rw [factor,foldArtin_mul,(foldArtin_eq_one_iff_generated k).mpr hk,one_mul]
  have w : writhe v = 5*s.exponent := by
    rw [← writhe_foldArtin,sameFold,writhe_foldArtin,reference_writhe]
  have folded := (same_fold_traces sameFold).trans (reference_traces s).2
  exact (normalized_fifthPower_unitJones_iff_seed_traces_signed s v w).trans
    ⟨fun h => h.1,fun h => ⟨h,folded⟩⟩

/-- Every normalized seed with unit Jones can be cycled to the reference
seed coset. If its normalized closure is nontrivial, the kernel factor
is nonidentity. -/
theorem normalized_fifthPower_seed_cyclic_kernel_factor
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩ = oneCoefficient) :
    ∃ (v : BraidWord 3) (k : ArtinWord 3),
      Cyclic (ofWord w) (ofWord v) ∧ GeneratedFoldKernel k ∧
      ofWord v = k*ofWord (fifthPowerReferenceSeed s) ∧
      coefficient (standardTracePolynomial v) = coefficient [(2*s.exponent,-1)] ∧
      (¬ IsUnknot ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩ → k ≠ 1) := by
  let r := fifthPowerReferenceSeed s
  have folded : Cyclic (foldArtin (ofWord w)) (foldArtin (ofWord r)) :=
    (normalized_fifthPower_seed_folded_canonicalForm s w wr unit).trans
      (normalized_fifthPower_seed_folded_canonicalForm s r (reference_writhe s) (reference_unit s)).symm
  obtain ⟨a,cycle,fold⟩ := exists_cyclic_of_foldArtin_cyclic folded
  obtain ⟨v,hv⟩ := Quotient.exists_rep a
  change ofWord v = a at hv
  subst a
  let k := ofWord v*(ofWord r)⁻¹
  have generated : GeneratedFoldKernel k :=
    (foldArtin_eq_one_iff_generated k).mp (mul_inv_mem_foldArtin_kernel fold)
  have factor : ofWord v = k*ofWord r := by
    change ofWord v = (ofWord v*(ofWord r)⁻¹)*ofWord r
    rw [mul_assoc,inv_mul,mul_one]
  have same := signedFullTwist_power_markov_of_cyclic cycle (-2*s.exponent) 5
  have standard := (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor s v generated factor).mp
    ((jonesCoefficient_markov same).symm.trans unit)
  refine ⟨v,k,cycle,generated,factor,standard,?_⟩
  intro nontrivial eq
  rw [eq,one_mul] at factor
  rw [factor] at cycle
  exact nontrivial ((signedFullTwist_power_markov_of_cyclic cycle (-2*s.exponent) 5).trans
    (fifthPowerReferenceSeed_isUnknot s))

/-- A nontrivial unit-Jones signed proper power at unit writhe comes
from a normalized seed of at least nine crossings in the reference
coset, with a nonidentity factor in the two-generator folding kernel. -/
theorem signedProperPower_counterexample_kernel_factor
    (s : Sign) (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (wr : writhe (addSignedFullTwists m (List.replicate n w).flatten) = s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (nontrivial : ¬ IsUnknot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩) :
    ∃ (v : BraidWord 3) (k : ArtinWord 3), 9 ≤ v.length ∧
      GeneratedFoldKernel k ∧ k ≠ 1 ∧ ofWord v = k*ofWord (fifthPowerReferenceSeed s) ∧
      coefficient (standardTracePolynomial v) = coefficient [(2*s.exponent,-1)] ∧
      MarkovEquivalent ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩
        ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 v).flatten⟩ := by
  let original := addSignedFullTwists m (List.replicate n w).flatten
  have sign : writhe original = 1 ∨ writhe original = -1 := by
    change writhe original = s.exponent at wr
    rw [wr]
    cases s <;> decide
  obtain ⟨seed,seedWr,move⟩ := exists_normalized_unitWrithe_signedProperPower w m n proper
    (isKnot_of_unitJones unit) unit sign
  change writhe seed = 5*writhe original at seedWr
  change MarkovEquivalent ⟨3,original⟩
    ⟨3,addSignedFullTwists (-2*writhe original) (List.replicate 5 seed).flatten⟩ at move
  change writhe original = s.exponent at wr
  rw [wr] at seedWr move
  have seedUnit := (jonesCoefficient_markov move).symm.trans unit
  obtain ⟨v,k,cycle,generated,factor,standard,ne⟩ :=
    normalized_fifthPower_seed_cyclic_kernel_factor s seed seedWr seedUnit
  have past := move.trans (signedFullTwist_power_markov_of_cyclic cycle (-2*s.exponent) 5)
  have vUnit := (jonesCoefficient_markov past).symm.trans unit
  have sameFold : foldArtin (ofWord v) = foldArtin (ofWord (fifthPowerReferenceSeed s)) := by
    rw [factor,foldArtin_mul,(foldArtin_eq_one_iff_generated k).mpr generated,one_mul]
  have vWrithe : writhe v = 5*s.exponent := by
    rw [← writhe_foldArtin,sameFold,writhe_foldArtin,reference_writhe]
  have long : 7 < v.length := by
    apply Nat.lt_of_not_ge
    intro short
    exact nontrivial (past.trans (signedFifthPower_isUnknot_of_shortSeed s v vWrithe short
      (isKnot_of_unitJones vUnit) vUnit))
  have countWrithe := writhe_eq_crossingCounts v
  have countLength := length_eq_crossingCounts v
  have enough : 9 ≤ v.length := by
    cases s <;> simp only [Sign.exponent] at vWrithe <;> omega
  exact ⟨v,k,enough,generated,ne (fun unknotted => nontrivial (move.trans unknotted)),factor,standard,past⟩

end Jones.TL₄
