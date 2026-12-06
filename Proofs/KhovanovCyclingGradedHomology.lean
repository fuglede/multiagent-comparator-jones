import Proofs.KhovanovAssociatedGraded
import Proofs.KhovanovDistantGradedHomology
import Proofs.BarNatanFilteredCycling

/-! Ordinary reduced Khovanov invariance under cycling and distant
commutation at any position in a braid word. -/

namespace Jones.Khovanov.Reduction

open ConcreteCube Linearization Pivot BarNatanBasepointCube BarNatanCycling

private noncomputable def originalLift (b : Braid) : FilteredLift (ofBraid b) where
  complex := complexAt (original b.word)
  filtered := by
    intro q v support
    change Above (fun s : State b.word => s.bidegree.2) q v at support
    change Above (fun s : State b.word => s.bidegree.2) q ((complexAt (original b.word)).d v)
    have marked : Above (quantumDegreeAt (original b.word)) q v := by
      simpa only [Above, quantumDegreeAt_original] using support
    simpa only [Above, quantumDegreeAt_original] using complexAt_filtered (original b.word) marked
  agrees := by
    intro q v support t same
    change Vector (State b.word) at v
    change State b.word at t
    change (complexAt (original b.word)).d (v : Vector (State b.word)) (t : State b.word) =
      (LinearizedCube.complex b.word).d v t
    rw [complexAt_original_d]
    exact BarNatanConjugation.associated_graded_coefficient support t same

private abbrev homological {n : Nat} {w : BraidWord n} (s : State w) : Int := s.bidegree.1

private theorem changeAt_homological {n : Nat} {w : BraidWord n} (x : Grid w)
    {h : Int} {v : Vector (State w)} (support : supportedIn homological h v) :
    supportedIn homological h (changeAt x v) := by
  intro t outside
  rw [changeAt, ← sum_false (BarNatanConjugation.fiber w t.bits)]
  apply sum_congr
  intro s hs
  have height : s.height = t.height := congrArg codeHeight (BarNatanConjugation.mem_fiber.mp hs)
  have same : homological s = homological t := congrArg (homologicalDegree w) height
  rw [support s (same ▸ outside)]
  rfl

private theorem nextState_homological {n : Nat} (c : Crossing n) (w : BraidWord n)
    (s : State (Before c w)) : homological (nextState c w s) = homological s := by
  have perm : (After c w).Perm (Before c w) := List.perm_append_comm (l₁ := w) (l₂ := [c])
  have signs : negativeCrossings (After c w) = negativeCrossings (Before c w) :=
    (perm.filter (fun x : Crossing n => x.sign == Sign.negative)).length_eq
  change homologicalDegree (After c w) (nextState c w s).height =
    homologicalDegree (Before c w) s.height
  simp only [homologicalDegree, State.height, nextState_bits, height_rotate, signs]

variable {n : Nat} (c : Crossing n) (w : BraidWord n)

private noncomputable def cycleForward : FilteredMap
    (ofBraid ⟨n, Before c w⟩) (ofBraid ⟨n, After c w⟩) where
  map v := nextVector c w (rebase (original _) (sourceMark c w) v)
  zeroMap := by
    change nextVector c w (rebase (original (Before c w)) (sourceMark c w) zero) = zero
    rw [rebase, changeAt_zero, changeAt_zero]
    rfl
  addMap u v := by
    change Vector (State (Before c w)) at u v
    change nextVector c w (rebase (original _) (sourceMark c w)
      (add (u : Vector (State (Before c w))) v)) = _
    rw [rebase, changeAt_add, changeAt_add]
    rfl
  filtered := by
    intro q v support
    change Above (fun s : State (Before c w) => s.bidegree.2) q v at support
    change Above (fun s : State (After c w) => s.bidegree.2) q (nextVector c w (rebase (original _) (sourceMark c w) v))
    have marked : Above (quantumDegreeAt (original (Before c w))) q v := by
      simpa only [Above, quantumDegreeAt_original] using support
    have moved := rebase_filtered (original (Before c w)) (sourceMark c w) marked
    simpa only [Above, quantumDegreeAt_original] using nextVector_filtered c w moved
  homological support := by
    rw [Int.add_zero]
    have moved := changeAt_homological (sourceMark c w) (changeAt_homological (original _) support)
    intro t outside
    have same : homological (t : State (After c w)) = homological (prevState c w t) :=
      (congrArg homological (next_prevState c w t)).symm.trans (nextState_homological c w (prevState c w t))
    exact moved _ (fun eq => outside (same.trans eq))

private noncomputable def cycleBackward : FilteredMap
    (ofBraid ⟨n, After c w⟩) (ofBraid ⟨n, Before c w⟩) where
  map v := rebase (sourceMark c w) (original _) (prevVector c w v)
  zeroMap := by
    change rebase (sourceMark c w) (original _) (zero : Vector (State (Before c w))) = zero
    rw [rebase, changeAt_zero, changeAt_zero]
  addMap u v := by
    change rebase (sourceMark c w) (original _) (add (prevVector c w u) (prevVector c w v)) = _
    rw [rebase, changeAt_add, changeAt_add]
    rfl
  filtered := by
    intro q v support
    change Above (fun s : State (After c w) => s.bidegree.2) q v at support
    change Above (fun s : State (Before c w) => s.bidegree.2) q (rebase (sourceMark c w) (original _) (prevVector c w v))
    have marked : Above (quantumDegreeAt (original (After c w))) q v := by
      simpa only [Above, quantumDegreeAt_original] using support
    have moved := prevVector_filtered c w marked
    simpa only [Above, quantumDegreeAt_original] using rebase_filtered (sourceMark c w) (original _) moved
  homological := by
    intro h v support
    rw [Int.add_zero]
    have moved : supportedIn homological h (prevVector c w v) := by
      intro s outside
      exact support (nextState c w s) (fun same => outside ((nextState_homological c w s).symm.trans same))
    exact changeAt_homological (original _) (changeAt_homological (sourceMark c w) moved)

/-- Moving the first crossing to the end preserves the full ordinary
reduced Khovanov degree table. -/
theorem homologyDegrees_rotate :
    (homologyDegrees ⟨n, Before c w⟩).Perm (homologyDegrees ⟨n, After c w⟩) := by
  let equivalence := GradedHomologyEquivalence.ofFilteredMaps (originalLift ⟨n, Before c w⟩)
    (originalLift ⟨n, After c w⟩) (cycleForward c w) (cycleBackward c w)
    (by
      intro v
      change Vector (State (Before c w)) at v
      change nextVector c w (rebase (original _) (sourceMark c w)
        ((complexAt (original _)).d (v : Vector (State (Before c w))))) = _
      rw [rebase_chain, nextVector_chain]
      rfl)
    (by
      intro v
      change Vector (State (After c w)) at v
      change rebase (sourceMark c w) (original _) (prevVector c w
        ((complexAt (original _)).d (v : Vector (State (After c w))))) = _
      rw [prevVector_chain, rebase_chain]
      rfl)
    (by
      intro v
      change Vector (State (Before c w)) at v
      change rebase (sourceMark c w) (original _) (prevVector c w (nextVector c w
        (rebase (original _) (sourceMark c w) (v : Vector (State (Before c w)))))) = v
      rw [prev_nextVector, rebase_back])
    (by
      intro v
      change Vector (State (After c w)) at v
      change nextVector c w (rebase (original _) (sourceMark c w)
        (rebase (sourceMark c w) (original _) (prevVector c w (v : Vector (State (After c w)))))) = v
      rw [rebase_back, next_prevVector])
  exact equivalence.degreeTable_perm (braidNormalForm _) (braidNormalForm _)

/-- Cycling an arbitrary prefix preserves all ordinary reduced Khovanov
bidegree multiplicities. -/
theorem homologyDegrees_cycle (u v : BraidWord n) :
    (homologyDegrees ⟨n, u ++ v⟩).Perm (homologyDegrees ⟨n, v ++ u⟩) := by
  induction u generalizing v with
  | nil => simp
  | cons c u ih =>
    have first := homologyDegrees_rotate c (u ++ v)
    have rest := ih (v ++ [c])
    simpa only [Before, After, List.cons_append, List.append_assoc, List.singleton_append]
      using first.trans (by simpa only [List.append_assoc, List.singleton_append] using rest)

/-- The two distant crossings may be preceded and followed by arbitrary
braid words. -/
theorem homologyDegrees_commute (u v : BraidWord n) (apart : c.index.val + 1 < d.index.val) :
    (homologyDegrees ⟨n, u ++ c :: d :: v⟩).Perm (homologyDegrees ⟨n, u ++ d :: c :: v⟩) := by
  apply (homologyDegrees_cycle u (c :: d :: v)).trans
  apply List.Perm.trans _ (homologyDegrees_cycle u (d :: c :: v)).symm
  simpa only [BarNatanDistant.Before, BarNatanDistant.After, List.cons_append] using
    homologyDegrees_commute_front c d (v ++ u) apart


end Jones.Khovanov.Reduction
