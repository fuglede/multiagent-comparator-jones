import Proofs.FourStrandFifthPowerTraceRigidity
import Proofs.JonesFirstMomentAtOne
import Proofs.FourStrandMixedFifthSeeds

/-!
Changing all crossing signs reflects the two seed trace polynomials.
This transports the exact writhe-one fifth-power criterion to writhe
minus one.
-/

namespace Jones.TL₄

open Lean.Grind SparseLaurent

private theorem coefficients_reflect_of_square_evaluations (p q : Polynomial)
    (h : ∀ a : Rat, 0 < a → evaluate (a^(2 : Int)) p = evaluate (a^(-2 : Int)) q) (e : Int) :
    coefficient p e = coefficient q (-e) := by
  have equal : coefficient (reindex p 2 0) = coefficient (reindex q (-2) 0) := by
    apply coefficient_eq_of_positive_evaluations
    intro a positive
    rw [evaluate_reindex a (Rat.ne_of_gt positive),evaluate_reindex a (Rat.ne_of_gt positive),
      Rat.zpow_zero,Rat.one_mul,Rat.one_mul]
    exact h a positive
  have atDegree := congrFun equal (2*e+0)
  rw [coefficient_reindex p (by decide),show 2*e+0 = (-2)*(-e)+0 by omega,
    coefficient_reindex q (by decide)] at atDegree
  exact atDegree

/-- Mirroring a seed reverses the Laurent exponents in each Burau trace. -/
theorem burauTraceCoefficients_mirror (w : BraidWord 3) (e : Int) :
    coefficient (standardTracePolynomial (w.map Crossing.mirror)) e =
      coefficient (standardTracePolynomial w) (-e) ∧
    coefficient (foldedTracePolynomial (w.map Crossing.mirror)) e =
      coefficient (foldedTracePolynomial w) (-e) := by
  have evaluation (a : Rat) (positive : 0 < a) :
      evaluate (a^(2 : Int)) (standardTracePolynomial (w.map Crossing.mirror)) =
        evaluate (a^(-2 : Int)) (standardTracePolynomial w) ∧
      evaluate (a^(2 : Int)) (foldedTracePolynomial (w.map Crossing.mirror)) =
        evaluate (a^(-2 : Int)) (foldedTracePolynomial w) := by
    have nozero : a ≠ 0 := Rat.ne_of_gt positive
    have minus : a^(-2 : Int) = (a^(2 : Int))⁻¹ := Rat.zpow_neg a 2
    have plus : a^(2 : Int) = a^(2 : Nat) := Rat.zpow_natCast a 2
    have inv : a^(-2 : Int) = (a⁻¹)^(2 : Nat) := by
      rw [minus,plus,Field.inv_pow]
    have standard := burauTraces_mirror_squares a⁻¹ a (Rat.inv_mul_cancel a nozero) w
    rw [← plus,← inv] at standard
    have hn : a^(-2 : Int) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos positive)
    have hp : a^(2 : Int) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos positive)
    rw [evaluate_standardTracePolynomial _ hp,evaluate_standardTracePolynomial _ hn,
      evaluate_foldedTracePolynomial _ hp,evaluate_foldedTracePolynomial _ hn,
      ← minus,minus,Rat.inv_inv,← minus]
    exact standard
  exact ⟨coefficients_reflect_of_square_evaluations _ _ (fun a h => (evaluation a h).1) e,
    coefficients_reflect_of_square_evaluations _ _ (fun a h => (evaluation a h).2) e⟩

private theorem eq_iff_of_reflection {f g target reflected : Int → Int}
    (h : ∀ e, f e = g (-e)) (r : ∀ e, target e = reflected (-e)) :
    f = target ↔ g = reflected := by
  constructor
  · intro same
    funext e
    have eq := congrFun same (-e)
    simpa only [h,r,Int.neg_neg] using eq
  · intro same
    funext e
    rw [h,r,same]

private theorem jones_mirror (b : Braid) (e : Int) :
    jonesCoefficient b.mirror e = jonesCoefficient b (-e) :=
  ThreeStrand.jonesCoefficient_mirror b.word e

private theorem unit_jones_mirror_iff (b : Braid) :
    jonesCoefficient b.mirror = oneCoefficient ↔ jonesCoefficient b = oneCoefficient := by
  apply eq_iff_of_reflection (jones_mirror b)
  intro e
  simp [oneCoefficient]

private theorem mirror_normalized_fifthPower_unit_iff (w : BraidWord 3) :
    let source : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 w).flatten⟩
    let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 (w.map Crossing.mirror)).flatten⟩
    jonesCoefficient source = oneCoefficient ↔ jonesCoefficient target = oneCoefficient := by
  let source : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 w).flatten⟩
  let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 (w.map Crossing.mirror)).flatten⟩
  change jonesCoefficient source = oneCoefficient ↔ jonesCoefficient target = oneCoefficient
  have move : MarkovEquivalent source.mirror target := mirror_doubleFullTwist_power w 5
  rw [← jonesCoefficient_markov move]
  exact (unit_jones_mirror_iff source).symm

private theorem positive_normalized_fifthPower_unit_iff (w : BraidWord 3) (wr : writhe w = 5) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 w).flatten⟩ = oneCoefficient ↔
    coefficient (standardTracePolynomial w) = coefficient [(2,-1)] ∧
      coefficient (foldedTracePolynomial w) = coefficient [(2,-1),(3,1)] := by
  constructor
  · intro unit
    exact (normalized_fifthPower_unitJones_iff_seed_traces w wr (isKnot_of_unitJones unit)).mp unit
  · rintro ⟨standard,folded⟩
    exact normalized_fifthPower_unitJones_of_seed_traces w wr standard folded

private theorem mirror_seed_standard_iff (w : BraidWord 3) :
    coefficient (standardTracePolynomial (w.map Crossing.mirror)) = coefficient [(2,-1)] ↔
      coefficient (standardTracePolynomial w) = coefficient [(-2,-1)] := by
  apply eq_iff_of_reflection (fun e => (burauTraceCoefficients_mirror w e).1)
  intro e
  simp [coefficient,show -e = -2 ↔ e = 2 by omega]

private theorem mirror_seed_folded_iff (w : BraidWord 3) :
    coefficient (foldedTracePolynomial (w.map Crossing.mirror)) = coefficient [(2,-1),(3,1)] ↔
      coefficient (foldedTracePolynomial w) = coefficient [(-2,-1),(-3,1)] := by
  apply eq_iff_of_reflection (fun e => (burauTraceCoefficients_mirror w e).2)
  intro e
  simp [coefficient,show -e = -2 ↔ e = 2 by omega,show -e = -3 ↔ e = 3 by omega]

/-- At either unit writhe, the normalized fifth power has unit Jones
polynomial exactly when the two Laurent seed traces have the prescribed
coefficients. The writhe sign reflects the two exponent patterns. -/
theorem normalized_fifthPower_unitJones_iff_seed_traces_signed
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent) :
    let b : Braid := ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩
    jonesCoefficient b = oneCoefficient ↔
      coefficient (standardTracePolynomial w) = coefficient [(2*s.exponent,-1)] ∧
      coefficient (foldedTracePolynomial w) = coefficient [(2*s.exponent,-1),(3*s.exponent,1)] := by
  cases s
  · exact positive_normalized_fifthPower_unit_iff w wr
  · let mirrorSeed := w.map Crossing.mirror
    let b : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 w).flatten⟩
    change jonesCoefficient b = oneCoefficient ↔
      coefficient (standardTracePolynomial w) = coefficient [(-2,-1)] ∧
      coefficient (foldedTracePolynomial w) = coefficient [(-2,-1),(-3,1)]
    have wrMirror : writhe mirrorSeed = 5 := by
      change writhe (w.map Crossing.mirror) = 5
      rw [writhe_mirror_eq,wr]
      rfl
    exact (mirror_normalized_fifthPower_unit_iff w).trans
      ((positive_normalized_fifthPower_unit_iff mirrorSeed wrMirror).trans
      (and_congr (mirror_seed_standard_iff w) (mirror_seed_folded_iff w)))

/-- In either unit-writhe normalized family, the Jones polynomial of
the seed is that of the trefoil with the same crossing sign. -/
theorem normalized_fifthPower_seed_jones_trefoil_signed
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent) :
    let b : Braid := ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩
    jonesCoefficient b = oneCoefficient →
      jonesCoefficient ⟨3,w⟩ = jonesCoefficient ⟨1,List.replicate 3 ⟨0,s⟩⟩ := by
  cases s
  · dsimp only
    intro unit
    exact normalized_fifthPower_seed_jones_trefoil w wr (isKnot_of_unitJones unit) unit
  · let b : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 w).flatten⟩
    let mirrorSeed := w.map Crossing.mirror
    let other : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 mirrorSeed).flatten⟩
    let trefoil : Braid := ⟨1,List.replicate 3 ⟨0,.negative⟩⟩
    change jonesCoefficient b = oneCoefficient → jonesCoefficient ⟨3,w⟩ = jonesCoefficient trefoil
    intro unit
    have targetUnit : jonesCoefficient other = oneCoefficient := (mirror_normalized_fifthPower_unit_iff w).mp unit
    have targetKnot : IsKnot other := isKnot_of_unitJones targetUnit
    have wrMirror : writhe mirrorSeed = 5 := by
      change writhe (w.map Crossing.mirror) = 5
      rw [writhe_mirror_eq,wr]
      rfl
    have same := normalized_fifthPower_seed_jones_trefoil mirrorSeed wrMirror targetKnot targetUnit
    change jonesCoefficient (⟨3,w⟩ : Braid).mirror = jonesCoefficient trefoil.mirror at same
    exact (eq_iff_of_reflection (jones_mirror ⟨3,w⟩) (jones_mirror trefoil)).mp same

/-- The characteristic polynomial of the standard Burau block of a
normalized unit-Jones fifth-power seed, for either writhe sign. -/
theorem normalized_fifthPower_seed_characteristicValue_signed
    (s : Sign) (w : BraidWord 3) (wr : writhe w = 5*s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 w).flatten⟩ = oneCoefficient)
    (t : Rat) (ht : t ≠ 0) (regular : t ≠ -1) (x : Rat) :
    standardBurauCharacteristicValue t t⁻¹ w x = (x+t^(2*s.exponent))*(x^2+t^(3*s.exponent)) := by
  have standard := ((normalized_fifthPower_unitJones_iff_seed_traces_signed s w wr).mp unit).1
  have trace (v : Rat) (hv : v ≠ 0) : standardBurauTrace v v⁻¹ w = -v^(2*s.exponent) := by
    rw [← evaluate_standardTracePolynomial v hv,evaluate_congr v (congrFun standard)]
    change ((-1 : Rat)*v^(2*s.exponent)+0) = -v^(2*s.exponent)
    grind only
  have hti : t⁻¹ ≠ 0 := by
    intro eq
    have inverse := Rat.mul_inv_cancel t ht
    rw [eq,Rat.mul_zero] at inverse
    exact (by decide : (0 : Rat) ≠ 1) inverse
  have dual := trace t⁻¹ hti
  rw [Rat.inv_inv,← Field.zpow_neg_one t, GeometricEvaluation.zpow_mul_exp ht,
    Int.neg_mul, Int.one_mul,Field.zpow_neg_one] at dual
  have fifth : (-t)^(5 : Int) = -t^(5 : Int) := by
    have cast (v : Rat) : v^(5 : Int) = v^(5 : Nat) := Rat.zpow_natCast v 5
    rw [cast,cast,show -t = (-1 : Rat)*t by grind only,CommSemiring.mul_pow,
      show (-1 : Rat)^5 = -1 by decide +kernel]
    grind only
  have determinant : (-t)^writhe w = -t^(5*s.exponent) := by
    rw [wr]
    cases s
    · exact fifth
    · change (-t)^(-5 : Int) = -t^(-5 : Int)
      rw [Rat.zpow_neg,Rat.zpow_neg,fifth,Field.inv_neg]
  have mixed : t^(5*s.exponent)*t^(-(2*s.exponent)) = t^(3*s.exponent) := by
    rw [← Rat.zpow_add ht,show 5*s.exponent+(-(2*s.exponent)) = 3*s.exponent by omega]
  have product : t^(2*s.exponent)*t^(3*s.exponent) = t^(5*s.exponent) := by
    rw [← Rat.zpow_add ht,show 2*s.exponent+3*s.exponent = 5*s.exponent by omega]
  rw [standardBurauCharacteristicValue_reciprocal t ht regular,trace t ht,dual,determinant]
  grind only

/-- A nontrivial unit-Jones knot in the signed proper-power family at
unit writhe has a normalized fifth-power seed with at least nine
crossings and both exact trace spectra. The seed itself is a knot with
the Jones polynomial of the corresponding trefoil. -/
theorem exists_normalized_seed_with_exact_traces_of_counterexample
    (s : Sign) (w : BraidWord 3) (m : Int) (n : Nat) (proper : 1 < n)
    (wr : writhe (addSignedFullTwists m (List.replicate n w).flatten) = s.exponent)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient)
    (nontrivial : ¬ IsUnknot ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩) :
    ∃ seed : BraidWord 3,
      9 ≤ seed.length ∧ writhe seed = 5*s.exponent ∧
      MarkovEquivalent ⟨3,addSignedFullTwists m (List.replicate n w).flatten⟩
        ⟨3,addSignedFullTwists (-2*s.exponent) (List.replicate 5 seed).flatten⟩ ∧
      coefficient (standardTracePolynomial seed) = coefficient [(2*s.exponent,-1)] ∧
      coefficient (foldedTracePolynomial seed) = coefficient [(2*s.exponent,-1),(3*s.exponent,1)] ∧
      IsKnot ⟨3,seed⟩ ∧ jonesCoefficient ⟨3,seed⟩ = jonesCoefficient ⟨1,List.replicate 3 ⟨0,s⟩⟩ := by
  let original := addSignedFullTwists m (List.replicate n w).flatten
  have sign : writhe original = 1 ∨ writhe original = -1 := by
    change writhe original = s.exponent at wr
    rw [wr]
    cases s <;> decide
  obtain ⟨seed,length,seedWrithe,move⟩ := exists_nine_crossing_normalized_seed_of_signedProperPower_counterexample
    w m n proper (isKnot_of_unitJones unit) unit nontrivial sign
  change writhe seed = 5*writhe original at seedWrithe
  change MarkovEquivalent ⟨3,original⟩
    ⟨3,addSignedFullTwists (-2*writhe original) (List.replicate 5 seed).flatten⟩ at move
  change writhe original = s.exponent at wr
  rw [wr] at seedWrithe move
  have targetUnit := (jonesCoefficient_markov move).symm.trans unit
  have traces := (normalized_fifthPower_unitJones_iff_seed_traces_signed s seed seedWrithe).mp targetUnit
  have seedJones := normalized_fifthPower_seed_jones_trefoil_signed s seed seedWrithe targetUnit
  have trefoilKnot : IsKnot ⟨1,List.replicate 3 ⟨0,s⟩⟩ := by
    cases s <;> change componentCount _ = 1 <;> decide +kernel
  have seedKnot : IsKnot ⟨3,seed⟩ := by
    apply (jonesAtOne_eq_one_iff_isKnot _).mp
    exact (jonesAtOne_congr seedJones).trans (jonesAtOne_of_isKnot trefoilKnot)
  exact ⟨seed,length,seedWrithe,move,traces.1,traces.2,seedKnot,seedJones⟩

end Jones.TL₄
