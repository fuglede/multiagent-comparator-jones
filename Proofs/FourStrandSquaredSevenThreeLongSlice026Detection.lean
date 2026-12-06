import Proofs.FourStrandSquaredSevenThreeLongSlice026

/-! The certified batch at positions 0, 2, and 6 rules out unit Jones. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- A first-to-first seven-run seed with longer runs at zero-based
positions 0, 2, and 6 and signed exponent `-2` at position 1 cannot
have unit Jones if the other runs have at most two squares. -/
theorem normalized_fifthPower_not_unitJones_of_long026_negTwo
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (fixed : b.signedCopies = -2)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < g.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_batch
    v a b c d e f g ha hb hc hd he hf hg positive 0 2 6 (by decide) (by decide)
    1 (by decide) (by decide) (by decide) (-2) fixed sevenThreeLongSlice026_negTwo long short factor

end Jones.TL₄.FoldKernelTransfer
