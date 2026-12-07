import Proofs.FourStrandSquaredSevenThreeLongSlice023TightZero
import Proofs.FourStrandSquaredSevenThreeLongSlice023TightOne

/-! Area, trace and derivative exclusions with longer positions 0, 2, and 3. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Both alternating differences are excluded for these longer positions. -/
theorem sevenThreeLongSlice023_checked : ∀ z ∈ ([0,1] : List Int),
    sevenThreeLongDifferenceWithTightRoots 0 2 3 z = true := by
  intro z mem
  have cases : z = 0 ∨ z = 1 := by simpa using mem
  rcases cases with rfl | rfl
  · exact sevenThreeLongSlice023_zero
  · exact sevenThreeLongSlice023_one

/-- With exactly the indicated three longer positions, the first-to-first
seven-run seed has no unit-Jones normalized fifth power. -/
theorem normalized_fifthPower_not_unitJones_of_long023
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < d.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠3 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_with_tight_roots
    v a b c d e f g ha hb hc hd he hf hg positive 0 2 3 (by decide) (by decide)
    sevenThreeLongSlice023_checked long short factor

end Jones.TL₄.FoldKernelTransfer
