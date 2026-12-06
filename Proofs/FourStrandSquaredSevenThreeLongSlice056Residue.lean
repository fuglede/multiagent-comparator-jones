import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! Area and modular trace exclusions for longer positions 0, 5, and 6. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The area and modular trace tests exclude all templates with longer
positions confined to `(0,5,6)`. -/
theorem sevenThreeLongResidueSlice056_checked : sevenThreeLongResidueSlice 0 5 6 = true :=
  sevenThreeLongResidueSlice_of_modFour 0 5 6 (by decide +kernel)

/-- In the first-to-first order, at least one exponent outside positions
0, 5, and 6 must have magnitude above two if the normalized fifth power
has unit Jones. -/
theorem normalized_fifthPower_not_unitJones_of_long056
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (short : ∀ h : Fin 7, h≠0 → h≠5 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_residue_slice
    v a b c d e f g ha hb hc hd he hf hg positive 0 5 6 (by decide) (by decide)
    sevenThreeLongResidueSlice056_checked short factor

end Jones.TL₄.FoldKernelTransfer
