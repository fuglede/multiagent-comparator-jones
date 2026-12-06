import Proofs.FourStrandFifthPowerKernel

/-!
# Single-generator factors in the four-strand folding kernel

At Burau parameter four, a power of the first kernel generator scales
three fixed eigendirections by `(-4)^n`, `1`, and `(-1/4)^n`.
The unit trace gives a quadratic equation for one of these eigenvalues.
-/

namespace Jones.TL₄

open SparseLaurent Lean.Grind
open ArtinWord (ofWord Cyclic)

/-- A two-crossing representative of the first kernel generator or its inverse. -/
def foldKernelFirstWord (s : Sign) : BraidWord 3 :=
  match s with
  | .positive => [⟨2,.positive⟩,⟨0,.negative⟩]
  | .negative => [⟨0,.positive⟩,⟨2,.negative⟩]

private def firstFactorSeed (s : Sign) (n : Nat) : BraidWord 3 :=
  (List.replicate n (foldKernelFirstWord s)).flatten ++ fifthPowerReferenceSeed .positive

private def eigenScale (s : Sign) : Rat :=
  match s with
  | .positive => -4
  | .negative => -(1/4)

private def firstTransform (x y : Rat) (u : Column3 Rat) : Column3 Rat :=
  fun i => if i = 0 then x*(u 0-u 1/5)+u 1/5
    else if i = 2 then y*(u 2-4*u 1/5)+4*u 1/5 else u 1

private theorem firstTransform_one (u : Column3 Rat) : firstTransform 1 1 u = u := by
  funext i
  rcases fin_three i with rfl | rfl | rfl <;> simp [firstTransform] <;> grind

private theorem firstTransform_mul (a b x y : Rat) (u : Column3 Rat) :
    firstTransform a b (firstTransform x y u) = firstTransform (a*x) (b*y) u := by
  funext i
  rcases fin_three i with rfl | rfl | rfl <;> simp [firstTransform] <;> grind

private theorem firstWord_transform (s : Sign) (u : Column3 Rat) :
    burauWord 4 (1/4) (foldKernelFirstWord s) u = firstTransform (eigenScale s.flip) (eigenScale s) u := by
  funext i
  rcases fin_three i with rfl | rfl | rfl <;> cases s <;>
    simp [burauWord,burauGenerator,foldKernelFirstWord,firstTransform,eigenScale,Sign.flip] <;> grind

private theorem firstWord_powers (s : Sign) (n : Nat) (w : BraidWord 3) (u : Column3 Rat) :
    burauWord 4 (1/4) ((List.replicate n (foldKernelFirstWord s)).flatten ++ w) u =
      firstTransform (eigenScale s.flip ^ n) (eigenScale s ^ n) (burauWord 4 (1/4) w u) := by
  induction n with
  | zero => simp [Rat.pow_zero,firstTransform_one]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc]
    have wordAppend (p q : BraidWord 3) (v : Column3 Rat) :
        burauWord 4 (1/4) (p++q) v = burauWord 4 (1/4) p (burauWord 4 (1/4) q v) := by
      induction p with
      | nil => rfl
      | cons c p hp => rw [List.cons_append,burauWord,hp,burauWord]
    rw [wordAppend,firstWord_transform,ih,firstTransform_mul,Rat.pow_succ,Rat.pow_succ,
      Rat.mul_comm (eigenScale s.flip),Rat.mul_comm (eigenScale s)]

private theorem firstFactorSeed_trace (s : Sign) (n : Nat) :
    standardBurauTrace (4:Rat) (1/4) (firstFactorSeed s n) =
      -(4/5)*(16*eigenScale s.flip^n+eigenScale s^n+3) := by
  simp only [standardBurauTrace,firstFactorSeed,firstWord_powers]
  let r := fifthPowerReferenceSeed .positive
  let col (i j : Fin 3) : Rat := burauWord 4 (1/4) r (supported j 1) i
  change firstTransform _ _ (fun i => col i 0) 0 + firstTransform _ _ (fun i => col i 1) 1 +
    firstTransform _ _ (fun i => col i 2) 2 = _
  have h00 : col 0 0 = -16 := by decide +kernel
  have h10 : col 1 0 = -16 := by decide +kernel
  have h11 : col 1 1 = 4 := by decide +kernel
  have h12 : col 1 2 = -4 := by decide +kernel
  have h22 : col 2 2 = -4 := by decide +kernel
  simp [firstTransform,h00,h10,h11,h12,h22]
  have inverseFive : (5 : Rat)*5⁻¹ = 1 := by decide +kernel
  grind

private theorem eigenScale_mul_powers (n : Nat) :
    eigenScale .positive ^ n * eigenScale .negative ^ n = 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have inverse : eigenScale .positive * eigenScale .negative = 1 := by decide +kernel
    calc
      _ = (eigenScale .positive ^ n * eigenScale .negative ^ n) *
          (eigenScale .positive * eigenScale .negative) := by grind
      _ = 1 := by rw [ih,inverse,Rat.one_mul]

private theorem trace_power_candidates (s : Sign) (n : Nat)
    (trace : standardBurauTrace (4:Rat) (1/4) (firstFactorSeed s n) = -16) :
    eigenScale .positive ^ n = 1 ∨ eigenScale .positive ^ n =
      (if s = .positive then 16 else 1/16) := by
  rw [firstFactorSeed_trace] at trace
  have atFour : (-(4/5) : Rat) * 5 = -4 := by decide +kernel
  have linear : 16*eigenScale s.flip ^ n+eigenScale s ^ n = 17 := by
    have := congrArg (fun q : Rat => q*5) trace
    change (-(4/5) : Rat) * _ * 5 = _ at this
    rw [Rat.mul_comm (-(4/5) * _) 5,← Rat.mul_assoc,Rat.mul_comm 5 (-(4/5)),atFour] at this
    grind
  have inverse := eigenScale_mul_powers n
  cases s
  · change 16*eigenScale .negative ^ n+eigenScale .positive ^ n = 17 at linear
    change _ ∨ eigenScale .positive ^ n = 16
    have quadratic : (eigenScale .positive ^ n-1)*(eigenScale .positive ^ n-16) = 0 := by
      grind
    exact (Rat.mul_eq_zero.mp quadratic).imp (by grind) (by grind)
  · change 16*eigenScale .positive ^ n+eigenScale .negative ^ n = 17 at linear
    change _ ∨ eigenScale .positive ^ n = 1/16
    have quadratic : (eigenScale .positive ^ n-1)*(16*eigenScale .positive ^ n-1) = 0 := by
      grind
    have inverseSixteen : (16 : Rat)*(1/16) = 1 := by decide +kernel
    exact (Rat.mul_eq_zero.mp quadratic).imp (by grind) (by grind)

private theorem four_pow_ge_one (n : Nat) : (1:Rat) ≤ 4^n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => rw [Rat.pow_succ]; grind

private theorem eigenScale_square (n : Nat) :
    (eigenScale .positive ^ n)^2 = ((4:Rat)^n)^2 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [Rat.pow_succ _ 1,Rat.pow_one] at ih ⊢
    simp only [Rat.pow_succ _ n]
    have base : eigenScale .positive = -4 := rfl
    grind

private theorem positive_eigen_candidates (s : Sign) (n : Nat)
    (trace : standardBurauTrace (4:Rat) (1/4) (firstFactorSeed s n) = -16) :
    n = 0 ∨ (s = .positive ∧ n = 2) := by
  have candidates := trace_power_candidates s n trace
  have square := eigenScale_square n
  rcases n with _ | _ | _ | n
  · exact Or.inl rfl
  · cases s <;> exact False.elim (by revert candidates; decide +kernel)
  · cases s
    · exact Or.inr ⟨rfl,rfl⟩
    · exact False.elim (by revert candidates; decide +kernel)
  · have large : (64:Rat) ≤ 4^(n+3) := by
      have := four_pow_ge_one n
      rw [show n+3 = (n+2)+1 by omega,Rat.pow_succ,Rat.pow_succ,Rat.pow_succ]
      grind
    have squared : (4096:Rat) ≤ ((4:Rat)^(n+3))^2 := by
      rw [Rat.pow_succ,Rat.pow_one]
      have first := Rat.mul_le_mul_of_nonneg_right large (by grind : 0 ≤ (4:Rat)^(n+3))
      have second := Rat.mul_le_mul_of_nonneg_right large (by decide +kernel : 0 ≤ (64:Rat))
      have starts : (4096:Rat) = 64*64 := by decide +kernel
      rw [starts]
      exact Rat.le_trans second (by simpa only [Rat.mul_comm 64] using first)
    rw [← square] at squared
    have impossible := squared
    rcases candidates with eq | eq
    · rw [eq] at impossible
      exact False.elim ((by decide +kernel : ¬ (4096:Rat) ≤ (1:Rat)^2) impossible)
    · cases s <;> rw [eq] at impossible
      · exact False.elim ((by decide +kernel : ¬ (4096:Rat) ≤ (16:Rat)^2) impossible)
      · exact False.elim ((by decide +kernel : ¬ (4096:Rat) ≤ ((1/16):Rat)^2) impossible)

open ArtinWord (generator mul_assoc mul_one inv_mul one_mul ofWord_append ofWord_cons ofWord_nil)

private abbrev a : Crossing 3 := ⟨0,.positive⟩
private abbrev b : Crossing 3 := ⟨1,.positive⟩
private abbrev c : Crossing 3 := ⟨2,.positive⟩
private abbrev aInv : Crossing 3 := ⟨0,.negative⟩
private abbrev shortSeed : BraidWord 3 := [b,a,c,c,c]

private theorem mixed_commute : ofWord [aInv,c] = ofWord [c,aInv] := by
  let p := generator (0 : Fin 3) .positive
  let q := generator (2 : Fin 3) .positive
  have commute : p*q = q*p := ArtinWord.generator_commute 0 2 (by decide)
  simp only [ofWord_cons,ofWord_nil,mul_one]
  change p⁻¹*q = q*p⁻¹
  calc
    p⁻¹*q = p⁻¹*((q*p)*p⁻¹) := by rw [mul_assoc q,ArtinWord.mul_inv,mul_one]
    _ = p⁻¹*((p*q)*p⁻¹) := by rw [← commute]
    _ = q*p⁻¹ := by rw [← mul_assoc p⁻¹ (p*q),← mul_assoc p⁻¹ p,inv_mul,one_mul]

private theorem cycle_words (p q : BraidWord 3) : Cyclic (ofWord (p++q)) (ofWord (q++p)) :=
  Cyclic.cycle (ofWord p) (ofWord q)

private theorem square_shortens : Cyclic (ofWord (firstFactorSeed .positive 2)) (ofWord shortSeed) := by
  have start := cycle_words [c] [aInv,c,aInv,a,b,a,b,c]
  change Cyclic (ofWord (firstFactorSeed .positive 2)) (ofWord ([aInv,c]++[aInv,a,b,a,b,c,c])) at start
  rw [ofWord_append,mixed_commute,← ofWord_append] at start
  have next := cycle_words [c,aInv] [aInv,a,b,a,b,c,c]
  have cancel (back : BraidWord 3) : ofWord ([aInv,a]++back) = ofWord back := by
    rw [ofWord_append]
    have cancelPair : ofWord [aInv,a] = 1 := Quotient.sound (.ofStep (.cancel 0 .negative))
    rw [cancelPair,one_mul]
  have initialMoves : Cyclic (ofWord (firstFactorSeed .positive 2)) (ofWord [b,a,b,c,c,c,aInv]) := by
    have path := start.trans next
    change Cyclic _ (ofWord ([aInv,a]++[b,a,b,c,c,c,aInv])) at path
    rwa [cancel] at path
  have braid : ofWord ([b,a,b]++[c,c,c,aInv]) = ofWord ([a,b,a]++[c,c,c,aInv]) :=
    Quotient.sound ((ArtinEq.ofStep (.braid 0 1 (by decide))).symm.context [] _)
  change Cyclic _ (ofWord ([b,a,b]++[c,c,c,aInv])) at initialMoves
  rw [braid] at initialMoves
  have last := cycle_words [a,b,a,c,c,c] [aInv]
  have path := initialMoves.trans last
  change Cyclic _ (ofWord ([aInv,a]++shortSeed)) at path
  rwa [cancel] at path

private theorem firstWord_class (s : Sign) :
    ofWord (foldKernelFirstWord s) = if s = .positive then foldKernelFirst else foldKernelFirst⁻¹ := by
  cases s
  · rfl
  · simp only [foldKernelFirstWord,foldKernelFirst,ofWord_cons,ofWord_nil,mul_one,
      ArtinWord.inv_mul_rev,ArtinWord.generator_inv]
    rfl

private theorem firstWord_generated (s : Sign) (n : Nat) :
    GeneratedFoldKernel (ofWord (List.replicate n (foldKernelFirstWord s)).flatten) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ofWord_append,firstWord_class]
    cases s
    · exact .mul .first ih
    · exact .mul (.inv .first) ih

/-- For the positive reference, no power of the first folding-kernel
generator gives a nontrivial unit-Jones normalized fifth power. -/
theorem normalized_fifthPower_isUnknot_of_first_kernel_power
    (v : BraidWord 3) (s : Sign) (n : Nat)
    (factor : ofWord v = ofWord (List.replicate n (foldKernelFirstWord s)).flatten *
      ofWord (fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) : IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  have factorEq : ofWord v = ofWord (firstFactorSeed s n) := factor
  have cycles : Cyclic (ofWord v) (ofWord (firstFactorSeed s n)) := factorEq ▸ .refl _
  have markov := signedFullTwist_power_markov_of_cyclic cycles (-2) 5
  have reducedUnit := (jonesCoefficient_markov markov).symm.trans unit
  have traces := (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    .positive (firstFactorSeed s n) (firstWord_generated s n) (ofWord_append _ _)).mp reducedUnit
  have trace := evaluate_congr (4:Rat) (congrFun traces)
  rw [evaluate_standardTracePolynomial 4 (by decide +kernel)] at trace
  have sample : evaluate 4 [(2 * Sign.positive.exponent,-1)] = -16 := by decide +kernel
  have inverseFour : (4 : Rat)⁻¹ = 1/4 := by decide +kernel
  rw [sample, inverseFour] at trace
  rcases positive_eigen_candidates s n trace with rfl | ⟨rfl,rfl⟩
  · exact markov.trans (fifthPowerReferenceSeed_isUnknot .positive)
  · have short := signedFullTwist_power_markov_of_cyclic square_shortens (-2) 5
    have shortUnit := (jonesCoefficient_markov short).symm.trans reducedUnit
    exact markov.trans (short.trans (signedFifthPower_isUnknot_of_shortSeed .positive shortSeed
      (by decide +kernel) (by decide) (isKnot_of_unitJones shortUnit) shortUnit))

/-- A word for the middle-generator conjugate of the first kernel generator
or its inverse. -/
def foldKernelSecondWord (s : Sign) : BraidWord 3 :=
  [b] ++ foldKernelFirstWord s ++ [⟨1,.negative⟩]

private theorem secondWord_class (s : Sign) :
    ofWord (foldKernelSecondWord s) = if s = .positive then foldKernelSecond else foldKernelSecond⁻¹ := by
  have exp : ofWord (foldKernelSecondWord s) =
      ArtinWord.conjugate (generator 1 .positive) (ofWord (foldKernelFirstWord s)) := by rfl
  rw [exp,firstWord_class]
  cases s
  · rfl
  · change ArtinWord.conjugate _ foldKernelFirst⁻¹ = foldKernelSecond⁻¹
    rw [ArtinWord.conjugate_inv]
    rfl

private abbrev referenceClass := ofWord (fifthPowerReferenceSeed .positive)

private theorem reference_secondWord (s : Sign) :
    ArtinWord.conjugate referenceClass (ofWord (foldKernelSecondWord s)) =
      ofWord (foldKernelFirstWord s.flip) := by
  have action : ArtinWord.conjugate referenceClass foldKernelSecond = foldKernelFirst⁻¹ :=
    foldKernel_positiveReference_conjugation.2
  rw [secondWord_class,firstWord_class]
  cases s
  · exact action
  · change ArtinWord.conjugate referenceClass foldKernelSecond⁻¹ = foldKernelFirst
    rw [ArtinWord.conjugate_inv,action,ArtinWord.inv_inv]

private theorem reference_second_powers (s : Sign) (n : Nat) :
    ArtinWord.conjugate referenceClass (ofWord (List.replicate n (foldKernelSecondWord s)).flatten) =
      ofWord (List.replicate n (foldKernelFirstWord s.flip)).flatten := by
  induction n with
  | zero => exact ArtinWord.conjugate_one _
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,ofWord_append,ArtinWord.conjugate_mul,
      reference_secondWord,ih]

/-- For the positive reference, no power of the second folding-kernel
generator gives a nontrivial unit-Jones normalized fifth power. -/
theorem normalized_fifthPower_isUnknot_of_second_kernel_power
    (v : BraidWord 3) (s : Sign) (n : Nat)
    (factor : ofWord v = ofWord (List.replicate n (foldKernelSecondWord s)).flatten *
      ofWord (fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) : IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  have conjugates : ArtinWord.conjugate referenceClass (ofWord v) = ofWord (firstFactorSeed s.flip n) := by
    have fixed : ArtinWord.conjugate referenceClass referenceClass = referenceClass :=
      ArtinWord.conjugate_eq_iff.mpr rfl
    rw [factor,ArtinWord.conjugate_mul,reference_second_powers,fixed,firstFactorSeed,ofWord_append]
  have cyclic : Cyclic (ofWord v) (ofWord (firstFactorSeed s.flip n)) :=
    (Cyclic.of_intertwiner (ArtinWord.conjugate_eq_iff.mp conjugates).symm).symm
  have markov := signedFullTwist_power_markov_of_cyclic cyclic (-2) 5
  exact markov.trans (normalized_fifthPower_isUnknot_of_first_kernel_power
    (firstFactorSeed s.flip n) s.flip n (ofWord_append _ _) ((jonesCoefficient_markov markov).symm.trans unit))

/-- The same exclusion applies to the negative reference and powers of
its mirrored kernel generators. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_kernel_power
    (v : BraidWord 3) (s : Sign) (n : Nat)
    (factor : ∃ f ∈ [foldKernelFirstWord s,foldKernelSecondWord s],
      ofWord (v.map Crossing.mirror) = ofWord (List.replicate n f).flatten *
        ofWord (fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  let source : Braid := ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩
  let mirrorSeed := v.map Crossing.mirror
  let target : Braid := ⟨3,addSignedFullTwists (-2) (List.replicate 5 mirrorSeed).flatten⟩
  have move : MarkovEquivalent source.mirror target := mirror_doubleFullTwist_power v 5
  have mirrorUnit : jonesCoefficient source.mirror = oneCoefficient := by
    funext j
    have reflection := ThreeStrand.jonesCoefficient_mirror source.word j
    change jonesCoefficient source.mirror j = jonesCoefficient source (-j) at reflection
    rw [reflection,congrFun unit (-j)]
    simp [oneCoefficient]
  have targetUnit := (jonesCoefficient_markov move).symm.trans mirrorUnit
  obtain ⟨word,member,h⟩ := factor
  simp at member
  have unknot : IsUnknot target := by
    rcases member with rfl | rfl
    · exact normalized_fifthPower_isUnknot_of_first_kernel_power mirrorSeed s n h targetUnit
    · exact normalized_fifthPower_isUnknot_of_second_kernel_power mirrorSeed s n h targetUnit
  exact (isUnknot_mirror_iff source).mp (move.trans unknot)

end Jones.TL₄
