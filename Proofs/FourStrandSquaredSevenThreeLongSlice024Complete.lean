import Proofs.FourStrandSquaredSevenThreeLongSlice024NegTwo
import Proofs.FourStrandSquaredSevenThreeLongSlice024NegOne
import Proofs.FourStrandSquaredSevenThreeLongSlice024One
import Proofs.FourStrandSquaredSevenThreeLongSlice024Two
import Proofs.FourStrandSquaredSevenPositionCycle

/-! Combining the four checked batches for longer runs at positions 0, 2, and 4. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The complete constant-block slice for longer runs at positions 0, 2, and 4. -/
theorem sevenThreeLongSlice024_checked : sevenThreeLongSliceWithConstantBlocks 0 2 4 = true := by
  apply sevenThreeLongSliceWithConstantBlocks_of_batches 0 2 4 1 (by decide) (by decide) (by decide)
  intro e mem
  have cases : e = -2 ∨ e = -1 ∨ e = 1 ∨ e = 2 := by simpa using mem
  rcases cases with rfl | rfl | rfl | rfl
  · exact sevenThreeLongSlice024_negTwo
  · exact sevenThreeLongSlice024_negOne
  · exact sevenThreeLongSlice024_one
  · exact sevenThreeLongSlice024_two

/-- A seven-run normalized fifth power cannot have unit Jones in the
first-to-first order when precisely positions 0, 2, and 4 have more than
two squares. -/
theorem normalized_fifthPower_not_unitJones_of_long024
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < e.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠4 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_slice_with_constant_blocks
    v a b c d e f g ha hb hc hd he hf hg positive 0 2 4 (by decide) (by decide)
    sevenThreeLongSlice024_checked long short factor

/-- Prefix duality carries longer positions 1, 3, and 5 in the
first-to-first order to the checked slice at positions 0, 2, and 4. -/
theorem normalized_fifthPower_not_unitJones_of_long135
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (long : 2 < b.signedCopies.natAbs ∧ 2 < d.signedCopies.natAbs ∧ 2 < f.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠1 → h≠3 → h≠5 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  have reflectedPositive : ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g], 0 < r.copies := by
    intro r mem
    change r ∈ (([a,b,c,d,e,f].map KernelRun.dual).reverse ++ [g]) at mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp left)
      exact positive s (List.mem_append_left [g] hs)
    · have eq : r = g := by simpa using right
      subst r
      exact positive g (by simp)
  have reflectedLong : 2 < f.dual.signedCopies.natAbs ∧ 2 < d.dual.signedCopies.natAbs ∧
      2 < b.dual.signedCopies.natAbs := by
    simpa [KernelRun.dual_signedCopies] using ⟨long.2.2,long.2.1,long.1⟩
  have reflectedShort : ∀ h : Fin 7, h≠0 → h≠2 → h≠4 →
      (sevenSquaredSignedExponents f.dual e.dual d.dual c.dual b.dual a.dual g h).natAbs ≤ 2 := by
    intro h h0 h2 h4
    have positions : ∀ h : Fin 7, h≠0 → h≠2 → h≠4 → h=1 ∨ h=3 ∨ h=5 ∨ h=6 := by decide
    rcases positions h h0 h2 h4 with rfl | rfl | rfl | rfl
    · change e.dual.signedCopies.natAbs ≤ 2
      have bound : e.signedCopies.natAbs ≤ 2 := short 4 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
    · change c.dual.signedCopies.natAbs ≤ 2
      have bound : c.signedCopies.natAbs ≤ 2 := short 2 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
    · change a.dual.signedCopies.natAbs ≤ 2
      have bound : a.signedCopies.natAbs ≤ 2 := short 0 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
    · exact short 6 (by decide) (by decide) (by decide)
  exact normalized_fifthPower_not_unitJones_of_long024 seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    reflectedPositive reflectedLong reflectedShort rfl reflectedUnit

/-- Cycling the second-to-second order gives the excluded positions
when its three longer runs are at `(1,3,5)` or `(2,4,6)`. -/
theorem normalized_fifthPower_not_unitJones_of_second_order_long135_or246
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true) (hf : f.second = false) (hg : g.second = true)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (positions : let w := sevenSquaredSignedExponents a b c d e f g
      (∀ h, 2 < (w h).natAbs ↔ h=1 ∨ h=3 ∨ h=5) ∨
      (∀ h, 2 < (w h).natAbs ↔ h=2 ∨ h=4 ∨ h=6))
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  obtain ⟨finalSide,cycledPositive,cycledUnit⟩ :=
    squared_second_seven_unitJones_cycle_dual v a b c d e f g ha positive factor unit
  let seed := squaredRunsSeed [b,c,d,e,f,g,a.dual]
  let w := sevenSquaredSignedExponents b c d e f g a.dual
  rcases positions with first | second
  · have translated (h : Fin 7) : 2 < (w h).natAbs ↔ h=0 ∨ h=2 ∨ h=4 := by
      have indices : ∀ h : Fin 7, h+1=1 ∨ h+1=3 ∨ h+1=5 ↔ h=0 ∨ h=2 ∨ h=4 := by decide
      change 2 < (sevenSquaredSignedExponents b c d e f g a.dual h).natAbs ↔ _
      rw [sevenSquaredSignedExponents_cycle_natAbs,first,indices]
    obtain ⟨long,short⟩ := sevenSquaredLongPositions_bounds w 0 2 4 translated
    exact normalized_fifthPower_not_unitJones_of_long024 seed b c d e f g a.dual
      hb hc hd he hf hg finalSide cycledPositive long short rfl cycledUnit
  · have translated (h : Fin 7) : 2 < (w h).natAbs ↔ h=1 ∨ h=3 ∨ h=5 := by
      have indices : ∀ h : Fin 7, h+1=2 ∨ h+1=4 ∨ h+1=6 ↔ h=1 ∨ h=3 ∨ h=5 := by decide
      change 2 < (sevenSquaredSignedExponents b c d e f g a.dual h).natAbs ↔ _
      rw [sevenSquaredSignedExponents_cycle_natAbs,second,indices]
    obtain ⟨long,short⟩ := sevenSquaredLongPositions_bounds w 1 3 5 translated
    exact normalized_fifthPower_not_unitJones_of_long135 seed b c d e f g a.dual
      hb hc hd he hf hg finalSide cycledPositive long short rfl cycledUnit

end Jones.TL₄.FoldKernelTransfer
