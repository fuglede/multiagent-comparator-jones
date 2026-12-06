import Proofs.FourStrandFoldKernelMoments

/-!
# The second Burau trace derivative on squared kernel letters

Both squared generators have identity Burau matrix at one. Their first
derivative is additive, and their second trace derivative records the
same signed ordered pairs as the derivative at minus one, with a
different coefficient. Comparing the two forces the ordered-pair
count to vanish for a unit-Jones normalized fifth power.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent LaurentCornerMatrix
open MatrixTraceDerivatives (FirstJet SecondJet monomialAtOne monomialAtOne_add jetValue_add jetSlope_add jetSlope_mul)
attribute [local instance] Lean.Grind.Ring.intCast

/-- Expand each letter into two identical copies. -/
def squareLetters (letters : List KernelLetter) : List KernelLetter := letters.flatMap (fun g => [g,g])

theorem kernelMoments_squareLetters (letters : List KernelLetter) :
    let m := kernelMoments letters
    kernelMoments (squareLetters letters) = ⟨2*m.firstSum,2*m.secondSum,4*m.orderedPairs⟩ := by
  induction letters with
  | nil => rfl
  | cons g gs ih =>
    change ((kernelMoments (squareLetters gs)).prepend g).prepend g = _
    rw [ih]
    obtain ⟨side,s⟩ := g
    cases side <;> cases s <;> simp [kernelMoments,KernelMoments.prepend,Sign.exponent] <;>
      congr 1 <;> omega

private theorem jetValue_mul [CommRing K] (a b : FirstJet K) : (a*b).value = a.value*b.value := rfl
@[local simp] private theorem value_zero [CommRing K] : (0 : FirstJet K).value = 0 := rfl
@[local simp] private theorem slope_zero [CommRing K] : (0 : FirstJet K).slope = 0 := rfl
@[local simp] private theorem value_one [CommRing K] : (1 : FirstJet K).value = 1 := rfl
@[local simp] private theorem slope_one [CommRing K] : (1 : FirstJet K).slope = 0 := rfl

private def row (a b c : K) (j : Fin 3) : K := if j = 0 then a else if j = 1 then b else c
private def rows (a b c : Fin 3 → K) (i j : Fin 3) : K := if i = 0 then a j else if i = 1 then b j else c j
private def pair (v d e : Int) : SecondJet := ⟨⟨v,d⟩,⟨d,e⟩⟩

private def referenceData : Matrix SecondJet :=
  rows (row (pair (-1) (-2) (-2)) (pair 1 1 0) (pair 0 1 2))
    (row (pair (-1) (-2) (-2)) (pair 1 1 0) (pair (-1) (-1) 0))
    (row 0 (pair 1 1 0) (pair (-1) (-1) 0))

private def squaredData (g : KernelLetter) : Matrix SecondJet :=
  match g with
  | (false,.positive) => rows (row (pair 1 (-2) 6) (pair 0 1 (-4)) 0) (row 0 1 0)
      (row 0 (pair 0 (-1) (-2)) (pair 1 2 2))
  | (false,.negative) => rows (row (pair 1 2 2) (pair 0 (-1) 0) 0) (row 0 1 0)
      (row 0 (pair 0 1 (-2)) (pair 1 (-2) 6))
  | (true,.positive) => rows (row (pair 1 (-1) 2) (pair 0 (-1) 6) (pair 0 1 (-6)))
      (row (pair 0 (-2) (-2)) (pair 1 0 4) (pair 0 2 (-2)))
      (row (pair 0 (-1) (-2)) (pair 0 1 0) (pair 1 1 2))
  | (true,.negative) => rows (row (pair 1 1 2) (pair 0 1 (-2)) (pair 0 (-1) 2))
      (row (pair 0 2 2) (pair 1 0 4) (pair 0 (-2) 2))
      (row (pair 0 1 (-2)) (pair 0 (-1) 4) (pair 1 (-1) 2))

local notation "jetMatrix" => burauMatrix (monomialAtOne 1) (monomialAtOne (-1))

private theorem reference_data : jetMatrix (fifthPowerReferenceSeed .positive) = referenceData := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem squared_data (g : KernelLetter) :
    jetMatrix (kernelWord g.1 g.2 ++ kernelWord g.1 g.2) = squaredData g := by
  funext i j
  obtain ⟨side,s⟩ := g
  cases side <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    decide +kernel

private def firstSlope (m : KernelMoments) (i j : Fin 3) : Int :=
  m.firstSum*rows (row (-2) 1 0) (row 0 0 0) (row 0 (-1) 2) i j+
  m.secondSum*rows (row (-1) (-1) 1) (row (-2) 0 2) (row (-1) 1 1) i j

private def secondFormula (m : KernelMoments) : Int :=
  -(2*m.firstSum-2*m.secondSum-1)*(2*m.firstSum-2*m.secondSum-1)-1-16*m.orderedPairs

private structure SquareState (a : Matrix SecondJet) (m : KernelMoments) : Prop where
  value : ∀ i j, (a i j).value.value = (if i = j then 1 else 0)
  slopeValue : ∀ i j, (a i j).slope.value = firstSlope m i j
  valueSlope : ∀ i j, (a i j).value.slope = firstSlope m i j
  curvature : (trace (mul a referenceData)).slope.slope = secondFormula m

private theorem SquareState.one : SquareState identity ⟨0,0,0⟩ := by
  constructor
  · intro i j
    by_cases same : i = j <;> simp [identity,same]
  · intro i j
    by_cases same : i = j <;> simp [identity,same,firstSlope]
  · intro i j
    by_cases same : i = j <;> simp [identity,same,firstSlope]
  · decide +kernel

private theorem SquareState.prepend {a : Matrix SecondJet} {m : KernelMoments} (valid : SquareState a m)
    (g : KernelLetter) : SquareState (mul (squaredData g) a) (m.prepend g) := by
  obtain ⟨side,s⟩ := g
  have old := valid.curvature
  simp [trace,mul,jetSlope_add,jetSlope_mul,referenceData,rows,row,pair,
    valid.value,valid.slopeValue,valid.valueSlope,firstSlope,secondFormula] at old
  constructor
  · intro i j
    cases side <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      simp [mul,jetValue_add,jetValue_mul,squaredData,rows,row,pair,valid.value]
  · intro i j
    cases side <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      simp [mul,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul,squaredData,rows,row,pair,valid.value,
        valid.slopeValue,firstSlope,KernelMoments.prepend,Sign.exponent] <;> grind only
  · intro i j
    cases side <;> cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      simp [mul,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul,squaredData,rows,row,pair,valid.value,
        valid.valueSlope,firstSlope,KernelMoments.prepend,Sign.exponent] <;> grind only
  · cases side <;> cases s <;>
      simp [trace,mul,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul,squaredData,referenceData,rows,row,pair,
        valid.value,valid.slopeValue,valid.valueSlope,firstSlope,KernelMoments.prepend,Sign.exponent,secondFormula] <;>
      grind only

private theorem word_state (letters : List KernelLetter) :
    SquareState (jetMatrix (kernelLettersWord (squareLetters letters))) (kernelMoments letters) := by
  induction letters with
  | nil => exact SquareState.one
  | cons g gs ih =>
    change SquareState (jetMatrix (kernelWord g.1 g.2 ++ (kernelWord g.1 g.2 ++
      kernelLettersWord (squareLetters gs)))) ((kernelMoments gs).prepend g)
    rw [← List.append_assoc,burauMatrix_append,squared_data]
    exact ih.prepend g

/-- Exact second derivative at one for products of squared kernel letters. -/
theorem squaredKernel_second_derivative (letters : List KernelLetter) :
    let m := kernelMoments letters
    (weightedEval monomialAtOne (standardTracePolynomial
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive))).slope.slope =
      -(2*m.firstSum-2*m.secondSum-1)*(2*m.firstSum-2*m.secondSum-1)-1-16*m.orderedPairs := by
  rw [(evaluate_tracePolynomials_by (weightedEval monomialAtOne) monomialAtOne rfl
    (weightedEval_addShift monomialAtOne monomialAtOne_add) rfl rfl _).1,
    ← burauMatrix_trace,burauMatrix_append,reference_data]
  exact (word_state letters).curvature

/-- Comparing the two derivatives forces zero ordered-pair count and
first minus second exponent sum equal to zero or one in square units. -/
theorem squaredKernel_constraints_of_standardTrace (letters : List KernelLetter)
    (traceEq : coefficient (standardTracePolynomial
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive)) = coefficient [(2,-1)]) :
    let m := kernelMoments letters
    m.orderedPairs = 0 ∧ (m.firstSum-m.secondSum = 0 ∨ m.firstSum-m.secondSum = 1) := by
  have minus := kernelOrders_equation_of_standardTrace (squareLetters letters) traceEq
  rw [kernelMoments_squareLetters] at minus
  dsimp only at minus ⊢
  have equal := weightedEval_congr monomialAtOne (congrFun traceEq)
  have second := congrArg (fun x : SecondJet => x.slope.slope) equal
  have sample : (weightedEval monomialAtOne [(2,-1)]).slope.slope = -2 := by decide +kernel
  rw [squaredKernel_second_derivative,sample] at second
  have zero : (kernelMoments letters).orderedPairs = 0 := by
    change (2*(kernelMoments letters).firstSum-2*(kernelMoments letters).secondSum-1)*
      (2*(kernelMoments letters).firstSum-2*(kernelMoments letters).secondSum-1)+
      8*(4*(kernelMoments letters).orderedPairs) = 1 at minus
    grind only
  refine ⟨zero,?_⟩
  have product : ((kernelMoments letters).firstSum-(kernelMoments letters).secondSum)*
      ((kernelMoments letters).firstSum-(kernelMoments letters).secondSum-1) = 0 := by grind only
  exact (Int.mul_eq_zero.mp product).imp id (by omega)

/-- The normalized closure determines the standard trace of a squared-letter seed. -/
theorem squaredKernel_standardTrace_of_unitJones (v : BraidWord 3) (letters : List KernelLetter)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    coefficient (standardTracePolynomial
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive)) = coefficient [(2,-1)] := by
  let seed := kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive
  have cyclic : ArtinWord.Cyclic (ArtinWord.ofWord v) (ArtinWord.ofWord seed) := factor ▸ .refl _
  have move := signedFullTwist_power_markov_of_cyclic cyclic (-2) 5
  exact (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    .positive seed (kernelLettersWord_generated (squareLetters letters)) (ArtinWord.ofWord_append _ _)).mp
    ((jonesCoefficient_markov move).symm.trans unit)

/-- The squared-letter moment restrictions apply to any Artin representative
of the corresponding positive reference seed. -/
theorem squaredKernel_constraints_of_unitJones (v : BraidWord 3) (letters : List KernelLetter)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let m := kernelMoments letters
    m.orderedPairs = 0 ∧ (m.firstSum-m.secondSum = 0 ∨ m.firstSum-m.secondSum = 1) :=
  squaredKernel_constraints_of_standardTrace letters
    (squaredKernel_standardTrace_of_unitJones v letters factor unit)

/-- The moment restrictions hold at the negative reference for products
of its mirrored squared generators. -/
theorem mirroredSquaredKernel_constraints_of_unitJones (v : BraidWord 3) (letters : List KernelLetter)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord
      (kernelLettersWord (squareLetters letters) ++ fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let m := kernelMoments letters
    m.orderedPairs = 0 ∧ (m.firstSum-m.secondSum = 0 ∨ m.firstSum-m.secondSum = 1) :=
  squaredKernel_constraints_of_unitJones (v.map Crossing.mirror) letters factor
    (normalized_fifthPower_mirror_unit v unit)

end Jones.TL₄.FoldKernelTransfer
