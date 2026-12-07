import Proofs.KhovanovGradedHomologyInvariance
import Proofs.BarNatanFilteredDistant

/-! Distant commutation at the front of a braid preserves the ordinary
reduced Khovanov homology degree table. -/

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot BarNatanDistant

variable {n : Nat} (c d : Crossing n) (w : BraidWord n)
    (apart : c.index.val + 1 < d.index.val)

private theorem forward_bidegree (s : State (Before c d w)) :
    (forward c d w apart s).bidegree = s.bidegree := by
  apply Prod.ext
  · have perm : (After c d w).Perm (Before c d w) := .swap _ _ _
    have signs : negativeCrossings (After c d w) = negativeCrossings (Before c d w) :=
      (perm.filter (fun x : Crossing n => x.sign == Sign.negative)).length_eq
    change homologicalDegree (After c d w) (forward c d w apart s).height =
      homologicalDegree (Before c d w) s.height
    simp only [homologicalDegree, State.height, forward_bits, height_swap, signs]
  · exact forward_quantum c d w apart s

private theorem forward_basis (s : State (Before c d w)) :
    forwardVector c d w apart (basis s) = basis (forward c d w apart s) := by
  funext t
  have equivalent : s = backward c d w apart t ↔ forward c d w apart s = t := by
    constructor
    · intro same
      rw [same, forward_backward]
    · intro same
      rw [← same, backward_forward]
  simp [forwardVector, basis, equivalent]

private theorem entry_zero {w : BraidWord n} (s t : State w)
    (different : s.bidegree.2 ≠ t.bidegree.2) : (LinearizedCube.complex w).d (basis s) t = false := by
  have support : supportedIn State.bidegree s.bidegree (basis s) := by
    intro a outside
    have distinct : s ≠ a := fun same => outside (congrArg State.bidegree same.symm)
    simp [basis, distinct]
  exact LinearizedCube.complex_bidegree support t
    (fun same => different (congrArg Prod.snd same).symm)

private theorem ordinary_entry (s t : State (Before c d w)) :
    (LinearizedCube.complex (Before c d w)).d (basis s) t =
      (LinearizedCube.complex (After c d w)).d (basis (forward c d w apart s)) (forward c d w apart t) := by
  by_cases same : s.bidegree.2 = t.bidegree.2
  · have entry := congrFun (forward_chain c d w apart (basis s)) (forward c d w apart t)
    rw [forward_at, forward_basis] at entry
    have left := BarNatanConjugation.associated_graded_coefficient
      (basis_above (fun a : State (Before c d w) => a.bidegree.2) s) t same.symm
    have right := BarNatanConjugation.associated_graded_coefficient
      (basis_above (fun a : State (After c d w) => a.bidegree.2) (forward c d w apart s))
      (forward c d w apart t) (by rw [forward_quantum, forward_quantum, same])
    exact left.symm.trans (entry.trans right)
  · rw [entry_zero s t same, entry_zero]
    simpa only [forward_quantum] using same

include apart in
/-- Distant crossings in either sign can be interchanged with the
remaining braid word kept arbitrary. -/
theorem homologyDegrees_commute_front :
    (homologyDegrees ⟨n, Before c d w⟩).Perm (homologyDegrees ⟨n, After c d w⟩) := by
  let equivalence : GradedHomologyEquivalence
      (ofBraid ⟨n, Before c d w⟩) (ofBraid ⟨n, After c d w⟩) :=
    .ofBasisReindexing _ _ (forward c d w apart) (backward c d w apart)
      (backward_forward c d w apart) (forward_backward c d w apart)
      (forward_bidegree c d w apart) (ordinary_entry c d w apart)
  exact equivalence.degreeTable_perm (braidNormalForm _) (braidNormalForm _)


end Jones.Khovanov.Reduction
