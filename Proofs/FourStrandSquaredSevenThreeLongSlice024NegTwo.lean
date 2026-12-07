import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! A trace-prefiltered batch for longer runs at positions 0, 2, and 4. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem check_negTwo : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-2) (-2) = true := by
  decide +kernel

private theorem check_negOne : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-2) (-1) = true := by
  decide +kernel

private theorem check_one : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-2) 1 = true := by
  decide +kernel

private theorem check_two : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-2) 2 = true := by
  decide +kernel

/-- The batch for longer runs at positions 0, 2, and 4 with prescribed
short exponent `-2` at position one. -/
theorem sevenThreeLongSlice024_negTwo : sevenThreeLongSliceBatchWithConstantBlocks 0 2 4 1 (-2) = true := by
  apply sevenThreeLongSliceBatchWithConstantBlocks_of_subbatches 0 2 4 1 3 (-2)
    (by decide) (by decide) (by decide) (by decide)
  intro f mem
  rw [← sevenThreeLongSliceSubbatchWithTracePrefilter_eq]
  have cases : f = -2 ∨ f = -1 ∨ f = 1 ∨ f = 2 := by simpa using mem
  rcases cases with rfl | rfl | rfl | rfl
  · exact check_negTwo
  · exact check_negOne
  · exact check_one
  · exact check_two

/-- At longer positions 0, 2, and 4 in the first-to-first order,
signed exponent `-2` at position one excludes unit Jones when the other
four runs are short. -/
theorem normalized_fifthPower_not_unitJones_of_long024_negTwo
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (fixed : b.signedCopies = -2)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < e.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠4 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_batch_with_constant_blocks
    v a b c d e f g ha hb hc hd he hf hg positive 0 2 4 (by decide) (by decide)
    1 (by decide) (by decide) (by decide) (-2) fixed sevenThreeLongSlice024_negTwo long short factor

end Jones.TL₄.FoldKernelTransfer
