import Proofs.FourStrandSquaredSevenThreeLongSlice026Detection
import Proofs.FourStrandSquaredSevenThreeLongSlice026NegOne
import Proofs.FourStrandSquaredSevenThreeLongSlice026OneRest
import Proofs.FourStrandSquaredSevenThreeLongSlice026Two
import Proofs.FourStrandSquaredSevenPositionCycle

/-! Jones exclusion for all short exponents at the indicated three longer positions. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- In the first-to-first order, a normalized four-strand fifth power
with seven nonempty alternating squared runs cannot have unit Jones if
its three runs longer than two squares are at positions 0, 2, and 6. -/
theorem normalized_fifthPower_not_unitJones_of_long026
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (long : 2 < a.signedCopies.natAbs ∧ 2 < c.signedCopies.natAbs ∧ 2 < g.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠0 → h≠2 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  have shortB : b.signedCopies.natAbs ≤ 2 := short 1 (by decide) (by decide) (by decide)
  have nonzeroB := b.signedCopies_ne_zero (positive _ (by simp))
  have cases : b.signedCopies = -2 ∨ b.signedCopies = -1 ∨
      b.signedCopies = 1 ∨ b.signedCopies = 2 := by omega
  have exclude (s : Int) (fixed : b.signedCopies = s)
      (checked : sevenThreeLongSliceBatchWithConstantBlocks 0 2 6 1 s = true) :
      jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
    normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_batch_with_constant_blocks
      v a b c d e f g ha hb hc hd he hf hg positive 0 2 6 (by decide) (by decide)
      1 (by decide) (by decide) (by decide) s fixed checked long short factor
  rcases cases with negTwo | negOne | one | two
  · exact normalized_fifthPower_not_unitJones_of_long026_negTwo v a b c d e f g
      ha hb hc hd he hf hg positive negTwo long short factor
  · exact exclude (-1) negOne sevenThreeLongSlice026_negOne
  · exact exclude 1 one sevenThreeLongSlice026_one
  · exact exclude 2 two sevenThreeLongSlice026_two

/-- The reflected first-to-first slice has the longer runs at positions
3, 5, and 6. Prefix duality preserves unit Jones and carries it to the
verified slice. -/
theorem normalized_fifthPower_not_unitJones_of_long356
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (long : 2 < d.signedCopies.natAbs ∧ 2 < f.signedCopies.natAbs ∧ 2 < g.signedCopies.natAbs)
    (short : ∀ h : Fin 7, h≠3 → h≠5 → h≠6 → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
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
      2 < g.signedCopies.natAbs := by
    simpa [KernelRun.dual_signedCopies] using ⟨long.2.1,long.1,long.2.2⟩
  have reflectedShort : ∀ h : Fin 7, h≠0 → h≠2 → h≠6 →
      (sevenSquaredSignedExponents f.dual e.dual d.dual c.dual b.dual a.dual g h).natAbs ≤ 2 := by
    intro h h0 h2 h6
    have positions : ∀ h : Fin 7, h≠0 → h≠2 → h≠6 → h=1 ∨ h=3 ∨ h=4 ∨ h=5 := by decide
    rcases positions h h0 h2 h6 with rfl | rfl | rfl | rfl
    · change e.dual.signedCopies.natAbs ≤ 2
      have bound : e.signedCopies.natAbs ≤ 2 := short 4 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
    · change c.dual.signedCopies.natAbs ≤ 2
      have bound : c.signedCopies.natAbs ≤ 2 := short 2 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
    · change b.dual.signedCopies.natAbs ≤ 2
      have bound : b.signedCopies.natAbs ≤ 2 := short 1 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
    · change a.dual.signedCopies.natAbs ≤ 2
      have bound : a.signedCopies.natAbs ≤ 2 := short 0 (by decide) (by decide) (by decide)
      simpa [KernelRun.dual_signedCopies] using bound
  exact normalized_fifthPower_not_unitJones_of_long026 seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    reflectedPositive reflectedLong reflectedShort rfl reflectedUnit

/-- In the second-to-second order, cycling gives the certified slices
when the three longer positions are `(0,1,3)` or `(0,4,6)`. -/
theorem normalized_fifthPower_not_unitJones_of_second_order_long013_or046
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = true) (hb : b.second = false) (hc : c.second = true)
    (hd : d.second = false) (he : e.second = true) (hf : f.second = false) (hg : g.second = true)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (positions : let w := sevenSquaredSignedExponents a b c d e f g
      (∀ h, 2 < (w h).natAbs ↔ h=0 ∨ h=1 ∨ h=3) ∨
      (∀ h, 2 < (w h).natAbs ↔ h=0 ∨ h=4 ∨ h=6))
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  obtain ⟨finalSide,cycledPositive,cycledUnit⟩ :=
    squared_second_seven_unitJones_cycle_dual v a b c d e f g ha positive factor unit
  let seed := squaredRunsSeed [b,c,d,e,f,g,a.dual]
  let w := sevenSquaredSignedExponents b c d e f g a.dual
  rcases positions with first | second
  · have translated (h : Fin 7) : 2 < (w h).natAbs ↔ h=0 ∨ h=2 ∨ h=6 := by
      have indices : ∀ h : Fin 7, h+1=0 ∨ h+1=1 ∨ h+1=3 ↔ h=0 ∨ h=2 ∨ h=6 := by decide
      change 2 < (sevenSquaredSignedExponents b c d e f g a.dual h).natAbs ↔ _
      rw [sevenSquaredSignedExponents_cycle_natAbs,first,indices]
    obtain ⟨long,short⟩ := sevenSquaredLongPositions_bounds w 0 2 6 translated
    exact normalized_fifthPower_not_unitJones_of_long026 seed b c d e f g a.dual
      hb hc hd he hf hg finalSide cycledPositive long short rfl cycledUnit
  · have translated (h : Fin 7) : 2 < (w h).natAbs ↔ h=3 ∨ h=5 ∨ h=6 := by
      have indices : ∀ h : Fin 7, h+1=0 ∨ h+1=4 ∨ h+1=6 ↔ h=3 ∨ h=5 ∨ h=6 := by decide
      change 2 < (sevenSquaredSignedExponents b c d e f g a.dual h).natAbs ↔ _
      rw [sevenSquaredSignedExponents_cycle_natAbs,second,indices]
    obtain ⟨long,short⟩ := sevenSquaredLongPositions_bounds w 3 5 6 translated
    exact normalized_fifthPower_not_unitJones_of_long356 seed b c d e f g a.dual
      hb hc hd he hf hg finalSide cycledPositive long short rfl cycledUnit

end Jones.TL₄.FoldKernelTransfer
