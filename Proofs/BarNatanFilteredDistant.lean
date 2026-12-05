import Proofs.BarNatanDistantStates
import Proofs.BarNatanFilteredCycling

/-! Distant commutation preserves the reduced Bar–Natan filtration in context. -/

namespace Jones.Khovanov.BarNatanDistant

open ConcreteCube Linearization Pivot
open BarNatanBasepointCube (original canonicalAboveAt canonical_basepoint quantumDegreeAt_original complexAt_original_d changeAt_original)
open BarNatanConjugation (fiber mem_fiber fiber_nodup monomialComplex conjugates_differential)
open BarNatanBasisChange (changeCube)
open Reduction (canonicalClassAbove)

noncomputable section

variable {n : Nat} (c d : Crossing n) (w : BraidWord n) (apart : c.index.val+1 < d.index.val)

/-- The state bijection induces a cochain map by reindexing coefficients. -/
def forwardVector (v : Vector (State (Before c d w))) : Vector (State (After c d w)) :=
  fun t => v (backward c d w apart t)

def backwardVector (v : Vector (State (After c d w))) : Vector (State (Before c d w)) :=
  fun s => v (forward c d w apart s)

@[simp] theorem forward_at (v : Vector (State (Before c d w))) (s : State (Before c d w)) :
    forwardVector c d w apart v (forward c d w apart s) = v s := congrArg v (backward_forward c d w apart s)

@[simp] theorem backward_forwardVector (v : Vector (State (Before c d w))) :
    backwardVector c d w apart (forwardVector c d w apart v) = v := funext (forward_at c d w apart v)

@[simp] theorem forward_backwardVector (v : Vector (State (After c d w))) :
    forwardVector c d w apart (backwardVector c d w apart v) = v := funext fun s => congrArg v (forward_backward c d w apart s)

private theorem forward_injective : Function.Injective (forwardVector c d w apart) := fun _ _ h => by
  simpa only [backward_forwardVector] using congrArg (backwardVector c d w apart) h

private theorem differential_commutes (v : Vector (State (Before c d w))) :
    forwardVector c d w apart (BarNatan.differential v) = BarNatan.differential (forwardVector c d w apart v) := by
  funext t
  have atForward (s : State (Before c d w)) : forwardVector c d w apart (BarNatan.differential v) (forward c d w apart s) =
      BarNatan.differential (forwardVector c d w apart v) (forward c d w apart s) := by
    rw [forward_at, BarNatan.differential, BarNatan.differential]
    change (sum (List.finRange (w.length+2)) _) = sum (List.finRange (w.length+2)) _
    conv => rhs; rw [← sum_perm (swapIndex_perm w.length), sum_map_eq]
    apply sum_congr
    intro j _
    rw [← forward_setState c d w apart, forward_at]
    have flag : BarNatan.downFlag (forward c d w apart s) (swapIndex j) = BarNatan.downFlag s j := by
      simp [BarNatan.downFlag, forward_free, swapBits]
    rw [flag]
  simpa only [forward_backward] using atForward (backward c d w apart t)

private theorem fiber_perm (bits : Fin (Before c d w).length → Bool) :
    ((fiber (Before c d w) bits).map (forward c d w apart)).Perm (fiber (After c d w) (swapBits bits)) := by
  have nd : ((fiber (Before c d w) bits).map (forward c d w apart)).Nodup := by
    refine List.pairwise_map.mpr ((fiber_nodup bits).imp ?_)
    intro u v ne h
    exact ne (by simpa only [backward_forward] using congrArg (backward c d w apart) h)
  apply (List.perm_ext_iff_of_nodup nd (fiber_nodup _)).mpr
  intro t
  constructor
  · intro hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    exact mem_fiber.mpr (congrArg swapBits (mem_fiber.mp hs))
  · intro ht
    have hb : (backward c d w apart t).bits = bits := by
      have := congrArg swapBits (mem_fiber.mp ht)
      simpa only [swapBits_twice, backward_bits] using this
    exact List.mem_map.mpr ⟨backward c d w apart t,mem_fiber.mpr hb,forward_backward c d w apart t⟩

private theorem change_commutes (v : Vector (State (Before c d w))) :
    forwardVector c d w apart (changeCube v) = changeCube (forwardVector c d w apart v) := by
  funext t
  have atForward (s : State (Before c d w)) : forwardVector c d w apart (changeCube v) (forward c d w apart s) =
      changeCube (forwardVector c d w apart v) (forward c d w apart s) := by
    rw [forward_at]
    simp only [BarNatanConjugation.changeCube_eq_transform, BarNatanConjugation.transform, forward_bits]
    rw [← sum_perm (fiber_perm c d w apart s.bits), sum_map_eq]
    apply sum_congr
    intro m hm
    rw [forward_at]
    exact congrArg (fun b => v m && b) (forward_coefficient c d w apart (mem_fiber.mp hm)).symm
  simpa only [forward_backward] using atForward (backward c d w apart t)

theorem forward_chain (v : Vector (State (Before c d w))) :
    forwardVector c d w apart ((monomialComplex (Before c d w)).d v) =
      (monomialComplex (After c d w)).d (forwardVector c d w apart v) := by
  change forwardVector c d w apart (BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.deformedRule v) =
    BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.deformedRule (forwardVector c d w apart v)
  rw [← conjugates_differential, ← conjugates_differential, change_commutes, differential_commutes, change_commutes]

theorem backward_chain (v : Vector (State (After c d w))) :
    backwardVector c d w apart ((monomialComplex (After c d w)).d v) =
      (monomialComplex (Before c d w)).d (backwardVector c d w apart v) := by
  apply forward_injective c d w apart
  rw [forward_chain, forward_backwardVector, forward_backwardVector]

theorem forward_filtered {q : Int} {v : Vector (State (Before c d w))} (support : Above (fun s => s.bidegree.2) q v) :
    Above (fun s => s.bidegree.2) q (forwardVector c d w apart v) := by
  intro t below
  have deg := forward_quantum c d w apart (backward c d w apart t)
  rw [forward_backward] at deg
  have less : (backward c d w apart t).bidegree.2 < q := by rw [← deg]; exact below
  exact support _ less

theorem backward_filtered {q : Int} {v : Vector (State (After c d w))} (support : Above (fun s => s.bidegree.2) q v) :
    Above (fun s => s.bidegree.2) q (backwardVector c d w apart v) := by
  intro s below
  have less : (forward c d w apart s).bidegree.2 < q := by rw [forward_quantum]; exact below
  exact support _ less

include apart in
private theorem canonicalAboveAt_swap (knot : IsKnot ⟨n, Before c d w⟩) (q : Int) :
    canonicalAboveAt ⟨n, Before c d w⟩ (original _) q ↔ canonicalAboveAt ⟨n, After c d w⟩ (original _) q := by
  have canonical (v : Vector (State (Before c d w))) :
      changeCube (forwardVector c d w apart v) (BarNatanColoring.canonical (After c d w)) =
        changeCube v (BarNatanColoring.canonical (Before c d w)) := by
    rw [← forward_canonical c d w apart knot, ← change_commutes, forward_at]
  simp only [canonicalAboveAt, Above, quantumDegreeAt_original, complexAt_original_d, changeAt_original]
  constructor
  · rintro ⟨v,support,cycle,coefficient⟩
    refine ⟨forwardVector c d w apart v,forward_filtered c d w apart support,?_,(canonical v).trans coefficient⟩
    rw [← forward_chain, cycle]
    rfl
  · rintro ⟨v,support,cycle,coefficient⟩
    refine ⟨backwardVector c d w apart v,backward_filtered c d w apart support,?_,?_⟩
    · rw [← backward_chain, cycle]
      rfl
    · rw [← canonical (backwardVector c d w apart v), forward_backwardVector]
      exact coefficient

include apart in
/-- The canonical knot filtration is invariant under exchanging two
leading distant crossings of arbitrary signs. -/
theorem canonical_swap (knot : IsKnot ⟨n, Before c d w⟩) (q : Int) :
    canonicalClassAbove ⟨n, Before c d w⟩ q ↔ canonicalClassAbove ⟨n, After c d w⟩ q :=
  (canonical_basepoint ⟨n, Before c d w⟩ knot (original _) q).symm.trans
    ((canonicalAboveAt_swap c d w apart knot q).trans
      (canonical_basepoint ⟨n, After c d w⟩ ((knot_swap c d w apart).mp knot) (original _) q))

variable {w}

open BarNatanCycling (knot_cycle canonical_cycle)

include apart in
/-- Distant commutation in an arbitrary context preserves knot status. -/
theorem knot_commute_in_context (front back : BraidWord n) :
    IsKnot ⟨n, front ++ [c,d] ++ back⟩ ↔ IsKnot ⟨n, front ++ [d,c] ++ back⟩ := by
  have first := knot_cycle front ([c,d] ++ back)
  have middle := knot_swap c d (back ++ front) apart
  have last := knot_cycle front ([d,c] ++ back)
  simp only [Before, After, List.append_assoc, List.cons_append, List.nil_append] at first middle last ⊢
  exact first.trans (middle.trans last.symm)

include apart in
/-- The Artin distant-commutation relation preserves the canonical
quantum filtration with any prefix and suffix. -/
theorem canonical_commute_in_context (front back : BraidWord n) (knot : IsKnot ⟨n, front ++ [c,d] ++ back⟩) (q : Int) :
    canonicalClassAbove ⟨n, front ++ [c,d] ++ back⟩ q ↔ canonicalClassAbove ⟨n, front ++ [d,c] ++ back⟩ q := by
  have knotInitial : IsKnot ⟨n, front ++ ([c,d] ++ back)⟩ := by simpa only [List.append_assoc] using knot
  have first := canonical_cycle front ([c,d] ++ back) knotInitial q
  have left : IsKnot ⟨n, Before c d (back ++ front)⟩ := by
    simpa only [Before, List.append_assoc, List.cons_append, List.nil_append] using (knot_cycle front ([c,d] ++ back)).mp knotInitial
  have middle := canonical_swap c d (back ++ front) apart left q
  have knotFinal : IsKnot ⟨n, front ++ ([d,c] ++ back)⟩ := by
    simpa only [List.append_assoc] using (knot_commute_in_context c d apart front back).mp knot
  have last := canonical_cycle front ([d,c] ++ back) knotFinal q
  simp only [Before, After, List.append_assoc, List.cons_append, List.nil_append] at first middle last ⊢
  exact first.trans (middle.trans last.symm)

end

end Jones.Khovanov.BarNatanDistant
