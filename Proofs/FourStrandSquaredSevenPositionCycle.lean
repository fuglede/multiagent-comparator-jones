import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! Transporting three longer-run positions under the seven-run cycle. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Dropping the initial run and appending its dual shifts all lengths one position. -/
theorem sevenSquaredSignedExponents_cycle_natAbs (a b c d e f g : KernelRun) :
    ∀ h : Fin 7, (sevenSquaredSignedExponents b c d e f g a.dual h).natAbs =
      (sevenSquaredSignedExponents a b c d e f g (h + 1)).natAbs := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  change b.signedCopies.natAbs = b.signedCopies.natAbs ∧
    c.signedCopies.natAbs = c.signedCopies.natAbs ∧
    d.signedCopies.natAbs = d.signedCopies.natAbs ∧
    e.signedCopies.natAbs = e.signedCopies.natAbs ∧
    f.signedCopies.natAbs = f.signedCopies.natAbs ∧
    g.signedCopies.natAbs = g.signedCopies.natAbs ∧
    a.dual.signedCopies.natAbs = a.signedCopies.natAbs ∧ True
  simp [KernelRun.dual_signedCopies]

/-- An exact description of the longer positions supplies the bounds of a slice check. -/
theorem sevenSquaredLongPositions_bounds (w : Fin 7 → Int) (i j k : Fin 7)
    (positions : ∀ h, 2 < (w h).natAbs ↔ h=i ∨ h=j ∨ h=k) :
    (2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs) ∧
      (∀ h, h≠i → h≠j → h≠k → (w h).natAbs ≤ 2) := by
  refine ⟨⟨(positions i).mpr (Or.inl rfl), (positions j).mpr (Or.inr (Or.inl rfl)),
    (positions k).mpr (Or.inr (Or.inr rfl))⟩, ?_⟩
  intro h hi hj hk
  apply Nat.le_of_not_gt
  intro large
  simpa [hi,hj,hk] using (positions h).mp large

/-- The cycle of a second-to-second unit-Jones seed preserves nonempty runs. -/
theorem squared_second_seven_unitJones_cycle_dual
    (v : BraidWord 3) (a b c d e f g : KernelRun) (ha : a.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.dual.second = false ∧
      (∀ r ∈ [b,c,d,e,f,g,a.dual], 0 < r.copies) ∧
      jonesCoefficient ⟨3,addSignedFullTwists (-2)
        (List.replicate 5 (squaredRunsSeed [b,c,d,e,f,g,a.dual])).flatten⟩ = oneCoefficient := by
  refine ⟨by simp [KernelRun.dual,ha], ?_, ?_⟩
  · intro r mem
    change r ∈ [b,c,d,e,f,g] ++ [a.dual] at mem
    rcases List.mem_append.mp mem with tail | last
    · exact positive r (List.mem_cons_of_mem _ tail)
    · have eq : r = a.dual := by simpa using last
      subst r
      exact positive a (by simp)
  · simpa [KernelRun.dual,ha] using squared_second_seven_unitJones_cycle v a b c d e f g ha factor unit

end Jones.TL₄.FoldKernelTransfer
