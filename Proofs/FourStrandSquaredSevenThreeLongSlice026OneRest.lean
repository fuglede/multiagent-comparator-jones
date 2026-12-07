import Proofs.FourStrandSquaredSevenThreeLongSlice026One

/-! Completing the constant-block batch with exponent 1 at position 1. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem one_negTwo : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 1 (-2) = true := by
  decide +kernel

private theorem one_negOne : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 1 (-1) = true := by
  decide +kernel

private theorem one_two : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 1 2 = true := by
  decide +kernel

/-- The complete batch for longer runs at positions 0, 2, and 6 and
prescribed exponent 1 at position 1. -/
theorem sevenThreeLongSlice026_one : sevenThreeLongSliceBatchWithConstantBlocks 0 2 6 1 1 = true := by
  apply sevenThreeLongSliceBatchWithConstantBlocks_of_subbatches 0 2 6 1 3 1 (by decide) (by decide) (by decide) (by decide)
  intro f mem
  have cases : f = -2 ∨ f = -1 ∨ f = 1 ∨ f = 2 := by simpa using mem
  rcases cases with rfl | rfl | rfl | rfl
  · exact one_negTwo
  · exact one_negOne
  · exact sevenThreeLongSlice026_one_one
  · exact one_two

/-- At the indicated longer positions, signed exponent `1` at position
1 excludes unit Jones when the other runs are short. -/
theorem normalized_fifthPower_not_unitJones_of_long026_one
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (fixed : b.signedCopies = 1)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < g.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_batch_with_constant_blocks
    v a b c d e f g ha hb hc hd he hf hg positive 0 2 6 (by decide) (by decide)
    1 (by decide) (by decide) (by decide) 1 fixed sevenThreeLongSlice026_one long short factor

end Jones.TL₄.FoldKernelTransfer
