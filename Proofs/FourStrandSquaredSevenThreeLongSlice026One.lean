import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! A constant-block certificate for a subbatch of positions 0, 2, and 6. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The sixteen short-exponent templates with exponent `1` at positions
1 and 3 are excluded by the constant-block checker. -/
theorem sevenThreeLongSlice026_one_one : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 1 1 = true := by
  decide +kernel

/-- For longer runs at zero-based positions 0, 2, and 6, the signed
exponents `1` at positions 1 and 3 are incompatible with unit Jones
when all four short runs have at most two squares. -/
theorem normalized_fifthPower_not_unitJones_of_long026_one_one
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (firstFixed : b.signedCopies = 1) (secondFixed : d.signedCopies = 1)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < g.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let w := sevenSquaredSignedExponents a b c d e f g
  have nonzero := sevenSquaredSignedExponents_nonzero a b c d e f g positive
  have checked := sevenThreeLongTemplateWithConstantBlocks_of_subbatch 0 2 6 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    1 1 w nonzero short firstFixed secondFixed sevenThreeLongSlice026_one_one
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template_with_constant_blocks
    v a b c d e f g ha hb hc hd he hf hg positive 0 2 6 (by decide) (by decide) checked long factor

end Jones.TL₄.FoldKernelTransfer
