import Proofs.FourStrandJonesTrace
import Proofs.FourStrandKernel
import Proofs.SparseLaurentSeparation
import Proofs.ClosurePermutation

/-!
# An exact Jones counterexample criterion from a Burau kernel word

Append the positive four-strand unknot word to Bigelow's commutator.
The result is a knot for every input word. If the reduced Burau action
of the input is trivial at the bracket parameters, interpolation
upgrades equality of the trace evaluations to exact coefficient
equality with the unknot.
-/

namespace Jones.TL₄

open ArtinWord (inverseWord)
open SparseLaurent ClosurePermutation

/-- The standard positive four-strand braid with unknot closure. -/
def unknotWord : BraidWord 3 := [⟨0, .positive⟩, ⟨1, .positive⟩, ⟨2, .positive⟩]

/-- Insert Bigelow's commutator ahead of a four-strand base braid. -/
def kernelInsertion (w base : BraidWord 3) : BraidWord 3 :=
  twistCommutator w ++ base

/-- Bigelow's commutator followed by the positive unknot word. -/
def kernelCandidate (w : BraidWord 3) : BraidWord 3 :=
  kernelInsertion w unknotWord

/-- At the parameters needed by the bracket formula, the input has trivial
four-strand reduced Burau action. A Laurent Burau kernel word has this
property. -/
def BurauKernelAtBracketParameters (w : BraidWord 3) : Prop :=
  ∀ a : Rat, a ≠ 0 → ∀ x, burauWord (a ^ (-4 : Int)) (a ^ (4 : Int)) w x = x

private theorem indices_inverseWord (w : BraidWord n) :
    (inverseWord w).map Crossing.index = (w.map Crossing.index).reverse := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [inverseWord, ih, List.reverse_cons]

private theorem follow_twist (x : Fin 4) :
    follow (firstThreeTwist.map Crossing.index) x.val = x.val := by
  have all : ∀ i : Fin 4, follow (firstThreeTwist.map Crossing.index) i.val = i.val := by decide
  exact all x

private theorem follow_twistInverse (x : Fin 4) :
    follow ((inverseWord firstThreeTwist).map Crossing.index) x.val = x.val := by
  have h := follow_reverse (firstThreeTwist.map Crossing.index) x.val
  rwa [follow_twist, ← indices_inverseWord] at h

private theorem follow_indices_append (u v : BraidWord n) (x : Nat) :
    follow ((u ++ v).map Crossing.index) x =
      follow (v.map Crossing.index) (follow (u.map Crossing.index) x) := by
  rw [List.map_append, follow, List.foldl_append]
  rfl

theorem kernelInsertion_permutation (w base : BraidWord 3) :
    strandPermutation (kernelInsertion w base) = strandPermutation base := by
  funext x
  apply Fin.ext
  change follow ((kernelInsertion w base).map Crossing.index) x.val = follow (base.map Crossing.index) x.val
  simp only [kernelInsertion, twistCommutator, follow_indices_append, follow_twist]
  have inverse := follow_twistInverse (strandPermutation w x)
  change follow (List.map Crossing.index (inverseWord firstThreeTwist))
    (follow (List.map Crossing.index w) x.val) = follow (List.map Crossing.index w) x.val at inverse
  rw [inverse, indices_inverseWord, follow_reverse]

theorem kernelInsertion_isKnot_iff (w base : BraidWord 3) :
    IsKnot ⟨3, kernelInsertion w base⟩ ↔ IsKnot ⟨3, base⟩ :=
  isKnot_iff_of_strandPermutation_eq _ _ (kernelInsertion_permutation w base)

theorem kernelCandidate_permutation (w : BraidWord 3) :
    strandPermutation (kernelCandidate w) = strandPermutation unknotWord :=
  kernelInsertion_permutation w unknotWord

/-- The candidate is a knot independently of the input's Burau matrix. -/
theorem kernelCandidate_isKnot (w : BraidWord 3) : IsKnot ⟨3, kernelCandidate w⟩ := by
  apply (isKnot_iff_of_strandPermutation_eq _ _ (kernelCandidate_permutation w)).2
  change componentCount (unknotWord.map fun c => (c.index, Routing.crossed)) = 1
  rw [componentCount_eq_cycleCount]
  decide +kernel

private theorem writhe_append (u v : BraidWord 3) : writhe (u ++ v) = writhe u + writhe v := by
  simp [writhe, List.sum_append]

private theorem writhe_inverse (w : BraidWord 3) : writhe (inverseWord w) = -writhe w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [inverseWord, writhe_append, ih]
    cases c with
    | mk i s => cases s <;> simp [writhe, Sign.flip, Sign.exponent] <;> omega

private theorem kernelInsertion_writhe (w base : BraidWord 3) :
    writhe (kernelInsertion w base) = writhe base := by
  simp only [kernelInsertion, twistCommutator, writhe_append, writhe_inverse]
  omega

private theorem kernelInsertion_burauTrace (t ti : Rat) (inv : t * ti = 1) (w base : BraidWord 3)
    (kernel : ∀ x, burauWord t ti w x = x) :
    standardBurauTrace t ti (kernelInsertion w base) = standardBurauTrace t ti base := by
  simp [standardBurauTrace, kernelInsertion, burauWord_append, burauWord_twistCommutator t ti inv w kernel]

private theorem kernelInsertion_foldedTrace (t ti : Rat) (inv : t * ti = 1) (w base : BraidWord 3) :
    foldedBurauTrace t ti (kernelInsertion w base) = foldedBurauTrace t ti base := by
  simp [foldedBurauTrace, kernelInsertion, foldedBurauWord_append, foldedBurauWord_twistCommutator t ti inv]

private theorem kernelInsertion_evaluate (w base : BraidWord 3)
    (kernel : BurauKernelAtBracketParameters w) (a : Rat) (ha : a ≠ 0) :
    evaluate a (ExactEvaluator.referencePolynomial ⟨3, kernelInsertion w base⟩) =
      evaluate a (ExactEvaluator.referencePolynomial ⟨3, base⟩) := by
  have inv : a ^ (-4 : Int) * a ^ (4 : Int) = 1 := by
    rw [← Rat.zpow_add ha, show (-4 : Int) + 4 = 0 by decide, Rat.zpow_zero]
  have traceEquality := evaluate_jones_burau a ha (kernelInsertion w base)
  rw [kernelInsertion_burauTrace _ _ inv w base (kernel a ha),
    kernelInsertion_foldedTrace _ _ inv, parity, kernelInsertion_writhe, ← parity,
    ← evaluate_jones_burau a ha base] at traceEquality
  have loopNonzero : loopValue a ≠ 0 := by
    have positive := traceWeight_pos a ha
    intro h
    rw [h] at positive
    grind
  have eq := congrArg (fun value => (loopValue a)⁻¹ * value) traceEquality
  simpa only [← Rat.mul_assoc, Rat.inv_mul_cancel _ loopNonzero, Rat.one_mul] using eq

/-- A Burau kernel input gives a commutator insertion preserving every
coefficient of the Jones polynomial, for any four-strand base word. -/
theorem kernelInsertion_jones (w base : BraidWord 3) (kernel : BurauKernelAtBracketParameters w) :
    jonesCoefficient ⟨3, kernelInsertion w base⟩ = jonesCoefficient ⟨3, base⟩ := by
  have coeff := coefficient_eq_of_evaluations _ _ (kernelInsertion_evaluate w base kernel)
  funext e
  simpa only [ExactEvaluator.referencePolynomial_correct] using congrFun coeff e

private theorem unknotWord_polynomial :
    ExactEvaluator.referencePolynomial ⟨3, unknotWord⟩ = [(0, 1)] := by
  decide +kernel

/-- A trivial reduced Burau action yields a knot with exact unit Jones
coefficients after forming the commutator and appending the unknot word. -/
theorem kernelCandidate_unitJones (w : BraidWord 3) (kernel : BurauKernelAtBracketParameters w) :
    jonesCoefficient ⟨3, kernelCandidate w⟩ = oneCoefficient := by
  change jonesCoefficient ⟨3, kernelInsertion w unknotWord⟩ = oneCoefficient
  rw [kernelInsertion_jones w unknotWord kernel]
  funext e
  rw [← ExactEvaluator.referencePolynomial_correct, unknotWord_polynomial]
  simp [coefficient, oneCoefficient]

/-- If a candidate also has a proof of Markov nontriviality, it satisfies
the counterexample statement of the challenge. -/
theorem counterexample_of_kernelCandidate (w : BraidWord 3) (kernel : BurauKernelAtBracketParameters w)
    (nontrivial : ¬ IsUnknot ⟨3, kernelCandidate w⟩) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b :=
  ⟨⟨3, kernelCandidate w⟩, kernelCandidate_isKnot w, kernelCandidate_unitJones w kernel, nontrivial⟩

end Jones.TL₄
