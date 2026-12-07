import Proofs.FourStrandFoldKernelRunMoments

/-!
# Duality of the positive-reference folding-kernel trace

A symmetric intertwining matrix exchanges the two Burau kernel
generators with their transposed inverses and interchanges the reference
with its transpose. This identifies the standard traces of a kernel
word and its reversed word with the generators swapped and signs flipped.
-/

namespace Jones.TL₄.FoldKernelTransfer

open LaurentCornerMatrix Lean.Grind SparseLaurent

/-- Reverse the letters, exchange the two kernel generators, and flip signs. -/
def dualKernelLetters (letters : List KernelLetter) : List KernelLetter :=
  letters.reverse.map fun g => (!g.1,g.2.flip)

private def transpose (a : Matrix Rat) : Matrix Rat := fun i j => a j i

private theorem transpose_mul (a b : Matrix Rat) : transpose (mul a b) = mul (transpose b) (transpose a) := by
  funext i j
  simp [transpose,mul]
  grind only

private def row (a b c : Rat) (j : Fin 3) : Rat := if j = 0 then a else if j = 1 then b else c

private def rows (a b c : Fin 3 → Rat) (i j : Fin 3) : Rat := if i = 0 then a j else if i = 1 then b j else c j

private def form (t : Rat) : Matrix Rat :=
  rows (row 1 (t+1) (t*t+t+1)) (row (t+1) (t*(1-t)*(t+1)) (t*(t+1)))
    (row (t*t+t+1) (t*(t+1)) (t*t))

private def scaledInverse (t : Rat) : Matrix Rat :=
  rows (row (-(t*t)) t (t*t)) (row t (-(t+1)) 1) (row (t*t) 1 (-1))

private def normFactor (t : Rat) : Rat := t*(t*t+1)*(t+1)

private theorem form_symmetric (t : Rat) : transpose (form t) = form t := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> rfl

private theorem inverse_symmetric (t : Rat) : transpose (scaledInverse t) = scaledInverse t := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> rfl

private theorem form_cancel (t : Rat) : mul (form t) (scaledInverse t) = scale (normFactor t) identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [form,scaledInverse,normFactor,mul,scale,identity,rows,row] <;> grind only

private theorem inverse_cancel (t : Rat) : mul (scaledInverse t) (form t) = scale (normFactor t) identity := by
  have eq := congrArg transpose (form_cancel t)
  rw [transpose_mul,inverse_symmetric,form_symmetric] at eq
  rw [eq]
  funext i j
  simp [transpose,scale,identity,eq_comm]

private theorem normFactor_not_zero (t : Rat) (pos : 0 < t) : normFactor t ≠ 0 := by
  have square := Rat.mul_pos pos pos
  have lhs : 0 < t*t+1 := by grind
  have rhs : 0 < t+1 := by grind
  exact Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos pos lhs) rhs)

private def crossingMatrix (t : Rat) (c : Crossing 3) : Matrix Rat :=
  fun i j => burauGenerator t t⁻¹ c (supported j 1) i

private theorem crossingMatrix_cons (t : Rat) (c : Crossing 3) (word : BraidWord 3) :
    burauMatrix t t⁻¹ (c::word) = mul (crossingMatrix t c) (burauMatrix t t⁻¹ word) := rfl

private theorem crossingMatrix_nil (t : Rat) : burauMatrix t t⁻¹ [] = identity := rfl

private theorem secondWord_eq (s : Sign) :
    foldKernelSecondWord s = [⟨1,.positive⟩] ++ foldKernelFirstWord s ++ [⟨1,.negative⟩] := rfl

private theorem generator_form (t : Rat) (ht : t ≠ 0) (g : KernelLetter) :
    mul (form t) (transpose (burauMatrix t t⁻¹ (kernelWord g.1 g.2))) =
      mul (burauMatrix t t⁻¹ (kernelWord (!g.1) g.2.flip)) (form t) := by
  have ti := Rat.mul_inv_cancel t ht
  obtain ⟨side,sign⟩ := g
  funext i j
  cases side <;> cases sign <;> rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;>
    simp only [kernelWord,Sign.flip,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      secondWord_eq,foldKernelFirstWord,List.cons_append,List.nil_append,crossingMatrix_cons,crossingMatrix_nil] <;>
    simp [form,rows,row,transpose,crossingMatrix,burauGenerator,supported,mul,identity] <;> grind only

private theorem reference_form (t : Rat) :
    mul (form t) (transpose (burauMatrix t t⁻¹ (fifthPowerReferenceSeed .positive))) =
      mul (burauMatrix t t⁻¹ (fifthPowerReferenceSeed .positive)) (form t) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp only [fifthPowerReferenceSeed,fifthPowerExampleSeed,crossingMatrix_cons,crossingMatrix_nil] <;>
    simp [form,rows,row,transpose,crossingMatrix,burauGenerator,supported,mul,identity] <;> grind only

private theorem word_form (t : Rat) (ht : t ≠ 0) (letters : List KernelLetter) :
    mul (form t) (transpose (burauMatrix t t⁻¹ (kernelLettersWord letters))) =
      mul (burauMatrix t t⁻¹ (kernelLettersWord (dualKernelLetters letters))) (form t) := by
  induction letters with
  | nil =>
    change mul (form t) (transpose identity) = mul identity (form t)
    have symm : transpose identity = identity := by funext i j; simp [transpose,identity,eq_comm]
    rw [symm,mul_identity,identity_mul]
  | cons g rest ih =>
    have dualCons : dualKernelLetters (g::rest) = dualKernelLetters rest++[(!g.1,g.2.flip)] := by
      simp [dualKernelLetters]
    change mul (form t) (transpose (burauMatrix t t⁻¹ (kernelWord g.1 g.2++kernelLettersWord rest))) = _
    rw [dualCons,kernelLettersWord_append,burauMatrix_append,burauMatrix_append,transpose_mul,
      ← mul_assoc,ih,mul_assoc _ (form t),generator_form t ht g,← mul_assoc]
    simp [kernelLettersWord]

private theorem trace_cancel (t : Rat) (pos : 0 < t) (a b : Matrix Rat)
    (related : mul (form t) (transpose a) = mul b (form t)) : trace a = trace b := by
  have scaled : mul (scale (normFactor t) identity) (transpose a) = mul (mul (scaledInverse t) b) (form t) := by
    rw [← inverse_cancel, mul_assoc,related,← mul_assoc]
  have tr := congrArg trace scaled
  rw [scale_mul_left,identity_mul,trace_scale,trace_mul_comm (mul (scaledInverse t) b),← mul_assoc,
    form_cancel,scale_mul_left,identity_mul,trace_scale] at tr
  change normFactor t*trace a = normFactor t*trace b at tr
  have nz := normFactor_not_zero t pos
  grind only

/-- The reversed word with swapped, inverted generators has exactly the
same standard trace after appending the positive reference. -/
theorem kernelLetters_dual_standardTrace (letters : List KernelLetter) :
    coefficient (standardTracePolynomial (kernelLettersWord (dualKernelLetters letters) ++ fifthPowerReferenceSeed .positive)) =
      coefficient (standardTracePolynomial (kernelLettersWord letters ++ fifthPowerReferenceSeed .positive)) := by
  apply coefficient_eq_of_positive_evaluations
  intro t pos
  have ht := Rat.ne_of_gt pos
  rw [evaluate_standardTracePolynomial t ht,evaluate_standardTracePolynomial t ht,
    ← burauMatrix_trace,← burauMatrix_trace,burauMatrix_append,burauMatrix_append,trace_mul_comm]
  symm
  apply trace_cancel t pos
  rw [transpose_mul,← mul_assoc,reference_form,mul_assoc _ (form t),word_form t ht,← mul_assoc]

/-- Unit Jones for the normalized fifth power is preserved by the duality. -/
theorem kernelLetters_dual_unitJones (letters : List KernelLetter) :
    let source := kernelLettersWord letters ++ fifthPowerReferenceSeed .positive
    let target := kernelLettersWord (dualKernelLetters letters) ++ fifthPowerReferenceSeed .positive
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 source).flatten⟩ = oneCoefficient ↔
      jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 target).flatten⟩ = oneCoefficient := by
  dsimp only
  have source := normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor .positive _
    (kernelLettersWord_generated letters) (ArtinWord.ofWord_append _ _)
  have target := normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor .positive _
    (kernelLettersWord_generated (dualKernelLetters letters)) (ArtinWord.ofWord_append _ _)
  simp only [Sign.exponent,Int.mul_one] at source target
  rw [source,target,kernelLetters_dual_standardTrace]

/-- Change a run to the other generator and flip its signed power. -/
def KernelRun.dual (r : KernelRun) : KernelRun := ⟨!r.second,r.sign.flip,r.copies⟩

@[simp] theorem KernelRun.dual_signedCopies (r : KernelRun) : r.dual.signedCopies = -r.signedCopies := by
  obtain ⟨side,sign,n⟩ := r
  cases sign <;> simp [KernelRun.dual,KernelRun.signedCopies,Sign.flip,Sign.exponent]

private theorem dual_runLetters (runs : List KernelRun) :
    dualKernelLetters (kernelRunLetters runs) = kernelRunLetters (runs.reverse.map KernelRun.dual) := by
  unfold dualKernelLetters kernelRunLetters
  rw [List.reverse_flatMap,List.map_flatMap,List.flatMap_map]
  simp [KernelRun.dual]

private theorem dual_squareLetters (letters : List KernelLetter) :
    dualKernelLetters (squareLetters letters) = squareLetters (dualKernelLetters letters) := by
  unfold dualKernelLetters squareLetters
  rw [List.reverse_flatMap,List.map_flatMap,List.flatMap_map]
  simp

/-- Reversing the squared runs and dualizing each run preserves unit Jones
for the normalized fifth power. -/
theorem squaredRunsSeed_dual_unitJones (runs : List KernelRun) :
    let source := squaredRunsSeed runs
    let target := squaredRunsSeed (runs.reverse.map KernelRun.dual)
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 source).flatten⟩ = oneCoefficient ↔
      jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 target).flatten⟩ = oneCoefficient := by
  have equal := kernelLetters_dual_unitJones (squareLetters (kernelRunLetters runs))
  dsimp only at equal
  rw [dual_squareLetters,dual_runLetters] at equal
  exact equal

end Jones.TL₄.FoldKernelTransfer
