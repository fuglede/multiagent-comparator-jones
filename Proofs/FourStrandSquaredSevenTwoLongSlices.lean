import Proofs.FourStrandSquaredSevenTwoLong

/-! Kernel-verified representative slices of the two-long-run certificate. -/

namespace Jones.TL₄.FoldKernelTransfer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with the two longer runs in the first two positions passes. -/
theorem sevenTwoLongSlice_first_two : sevenTwoLongSlice 0 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with the two longer runs in positions three and four passes. -/
theorem sevenTwoLongSlice_third_fourth : sevenTwoLongSlice 2 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with longer runs at positions one and six passes. -/
theorem sevenTwoLongSlice_first_sixth : sevenTwoLongSlice 0 5 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with longer runs at positions two and seven passes. -/
theorem sevenTwoLongSlice_second_seventh : sevenTwoLongSlice 1 6 = true := by decide +kernel

/-- Unit Jones is excluded when the two longer runs occupy the first
pair or the third and fourth positions in the first-to-first order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_at_two_checked_positions
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (i j : Fin 7) (positions : (i=0 ∧ j=1) ∨ (i=2 ∧ j=3))
    (longExactly : ∀ k : Fin 7, 2 < ([a,b,c,d,e,f,g][k.val]'k.isLt).copies ↔ k=i ∨ k=j)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  rcases positions with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_checked_slice
      v a b c d e f g ha hb hc hd he hf hg positive 0 1 (by decide) sevenTwoLongSlice_first_two longExactly factor
  · exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_checked_slice
      v a b c d e f g ha hb hc hd he hf hg positive 2 3 (by decide) sevenTwoLongSlice_third_fourth longExactly factor

/-- The three exceptional affine families are excluded by the trace
second derivative for their full unbounded range of longer exponents. -/
theorem normalized_fifthPower_not_unitJones_of_equalPowerSeven_families
    (v : BraidWord 3) (runs : List KernelRun) (n c d : Int) (long : 2 < n.natAbs)
    (shape : (c = -1 ∧ d = 1) ∨ (c = -1 ∧ d = 2) ∨ (c = -2 ∧ d = 1))
    (pairs : runs.map (fun r => (r.second,r.signedCopies)) =
      [(false,1),(true,n),(false,c),(true,d),(false,n),(true,-1),(false,1)])
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs)) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have second := signedSquaredRunSecondScaled_of_unitJones v runs factor unit
  rw [pairs] at second
  exact equalPowerSeven_second_ne_target n c d long shape second

end Jones.TL₄.FoldKernelTransfer
