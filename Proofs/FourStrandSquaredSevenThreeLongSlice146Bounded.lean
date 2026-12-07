import Proofs.FourStrandSquaredSevenThreeLongSlice146BoundedZero
import Proofs.FourStrandSquaredSevenThreeLongSlice146BoundedOne

/-! Area, trace and derivative exclusions with longer positions 1, 4, and 6. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Both alternating differences are excluded for these longer positions. -/
theorem sevenThreeLongSlice146_checked : ∀ z ∈ ([0,1] : List Int),
    sevenThreeLongDifferenceWithBoundedCaps 1 4 6 z = true := by
  intro z mem
  have cases : z = 0 ∨ z = 1 := by simpa using mem
  rcases cases with rfl | rfl
  · exact sevenThreeLongSlice146_zero
  · exact sevenThreeLongSlice146_one

/-- With exactly the indicated three longer positions, the first-to-first
seven-run seed has no unit-Jones normalized fifth power. -/
theorem normalized_fifthPower_not_unitJones_of_long146
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (long : 2 < b.signedCopies.natAbs ∧ 2 < e.signedCopies.natAbs ∧ 2 < g.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠1 → h≠4 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_with_bounded_caps
    v a b c d e f g ha hb hc hd he hf hg positive 1 4 6 (by decide) (by decide)
    sevenThreeLongSlice146_checked long short factor

end Jones.TL₄.FoldKernelTransfer
