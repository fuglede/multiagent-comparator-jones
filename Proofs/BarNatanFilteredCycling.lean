import Proofs.BarNatanCyclingStates

/-! Moving the cut of a braid preserves the canonical Bar–Natan filtration. -/

namespace Jones.Khovanov.BarNatanCycling

open ConcreteCube ChainBasis Linearization Pivot
open BarNatanBasepointCube
open BarNatanConjugation (fiber mem_fiber fiber_nodup)
open Reduction (canonicalClassAbove)

noncomputable section

variable {n : Nat} (c : Crossing n) (w : BraidWord n)

/-- Rotate a cochain using the bijection of enhanced states. -/
def nextVector (v : Vector (State (Before c w))) : Vector (State (After c w)) :=
  fun s => v (prevState c w s)

def prevVector (v : Vector (State (After c w))) : Vector (State (Before c w)) :=
  fun s => v (nextState c w s)

@[simp] theorem nextVector_at (v : Vector (State (Before c w))) (s : State (Before c w)) :
    nextVector c w v (nextState c w s) = v s := congrArg v (prev_nextState c w s)

@[simp] theorem prev_nextVector (v : Vector (State (Before c w))) : prevVector c w (nextVector c w v) = v := by
  funext s
  exact nextVector_at c w v s

@[simp] theorem next_prevVector (v : Vector (State (After c w))) : nextVector c w (prevVector c w v) = v := by
  funext s
  exact congrArg v (next_prevState c w s)

private theorem nextVector_injective : Function.Injective (nextVector c w) := fun _ _ h => by
  simpa only [prev_nextVector] using congrArg (prevVector c w) h

private theorem nextVector_differential (v : Vector (State (Before c w))) :
    nextVector c w (BarNatan.differential v) = BarNatan.differential (nextVector c w v) := by
  funext t
  have atNext (s : State (Before c w)) :
      nextVector c w (BarNatan.differential v) (nextState c w s) =
        BarNatan.differential (nextVector c w v) (nextState c w s) := by
    rw [nextVector_at, BarNatan.differential, BarNatan.differential, ← sum_perm (index_perm c w), sum_map_eq]
    apply sum_congr
    intro j _
    rw [← nextState_setState c w, nextVector_at]
    have flag : BarNatan.downFlag (nextState c w s) (nextIndex c w j) = BarNatan.downFlag s j := by
      simp [BarNatan.downFlag, nextState_free, nextBits]
    rw [flag]
  simpa only [next_prevState] using atNext (prevState c w t)

private theorem fiber_perm (bits : Fin (Before c w).length → Bool) :
    ((fiber (Before c w) bits).map (nextState c w)).Perm (fiber (After c w) (nextBits c w bits)) := by
  have nd : ((fiber (Before c w) bits).map (nextState c w)).Nodup := by
    refine List.pairwise_map.mpr ((fiber_nodup bits).imp ?_)
    intro u v ne h
    exact ne (by simpa only [prev_nextState] using congrArg (prevState c w) h)
  apply (List.perm_ext_iff_of_nodup nd (fiber_nodup _)).mpr
  intro t
  constructor
  · intro hm
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    exact mem_fiber.mpr (congrArg (nextBits c w) (mem_fiber.mp hs))
  · intro ht
    have hb : (prevState c w t).bits = bits := by
      have := congrArg (prevBits c w) (mem_fiber.mp ht)
      simpa only [prev_nextBits, prevState_bits] using this
    exact List.mem_map.mpr ⟨prevState c w t,mem_fiber.mpr hb,next_prevState c w t⟩

private theorem nextVector_change (v : Vector (State (Before c w))) :
    nextVector c w (changeAt (sourceMark c w) v) = changeAt (original (After c w)) (nextVector c w v) := by
  funext t
  have atNext (s : State (Before c w)) :
      nextVector c w (changeAt (sourceMark c w) v) (nextState c w s) =
        changeAt (original (After c w)) (nextVector c w v) (nextState c w s) := by
    rw [nextVector_at]
    simp only [changeAt, nextState_bits, relabeled_original]
    rw [← sum_perm (fiber_perm c w s.bits), sum_map_eq]
    apply sum_congr
    intro m hm
    rw [nextVector_at]
    exact congrArg (fun b => v m && b) (nextState_coefficient c w (mem_fiber.mp hm)).symm
  simpa only [next_prevState] using atNext (prevState c w t)

/-- Cycling with the mark transported is a chain map in the monomial basis. -/
theorem nextVector_chain (v : Vector (State (Before c w))) :
    nextVector c w ((complexAt (sourceMark c w)).d v) = (complexAt (original (After c w))).d (nextVector c w v) := by
  simp only [complexAt, nextVector_change, nextVector_differential]

theorem prevVector_chain (v : Vector (State (After c w))) :
    prevVector c w ((complexAt (original (After c w))).d v) = (complexAt (sourceMark c w)).d (prevVector c w v) := by
  apply nextVector_injective c w
  rw [nextVector_chain, next_prevVector, next_prevVector]

/-- Cycling with the mark transported preserves quantum support. -/
theorem nextVector_filtered {q : Int} {v : Vector (State (Before c w))}
    (support : Above (quantumDegreeAt (sourceMark c w)) q v) :
    Above (quantumDegreeAt (original (After c w))) q (nextVector c w v) := by
  intro t below
  have degree := nextState_quantum c w (prevState c w t)
  rw [next_prevState] at degree
  exact support _ (degree ▸ below)

theorem prevVector_filtered {q : Int} {v : Vector (State (After c w))}
    (support : Above (quantumDegreeAt (original (After c w))) q v) :
    Above (quantumDegreeAt (sourceMark c w)) q (prevVector c w v) := by
  intro s below
  exact support _ (nextState_quantum c w s ▸ below)

private theorem canonicalAboveAt_rotate (knot : IsKnot ⟨n, Before c w⟩) (q : Int) :
    canonicalAboveAt ⟨n, Before c w⟩ (sourceMark c w) q ↔ canonicalAboveAt ⟨n, After c w⟩ (original _) q := by
  have canonical (v : Vector (State (Before c w))) :
      changeAt (original (After c w)) (nextVector c w v) (BarNatanColoring.canonical (After c w)) =
        changeAt (sourceMark c w) v (BarNatanColoring.canonical (Before c w)) := by
    rw [← nextState_canonical c w knot, ← nextVector_change, nextVector_at]
  constructor
  · rintro ⟨v,support,cycle,coefficient⟩
    refine ⟨nextVector c w v,nextVector_filtered c w support,?_,(canonical v).trans coefficient⟩
    rw [← nextVector_chain, cycle]
    rfl
  · rintro ⟨v,support,cycle,coefficient⟩
    refine ⟨prevVector c w v,prevVector_filtered c w support,?_,?_⟩
    · rw [← prevVector_chain, cycle]
      rfl
    · rw [← canonical (prevVector c w v), next_prevVector]
      exact coefficient

/-- Moving the first crossing of a knot braid to the end preserves the
canonical filtration at every integer threshold. -/
theorem canonical_rotate (knot : IsKnot ⟨n, Before c w⟩) (q : Int) :
    canonicalClassAbove ⟨n, Before c w⟩ q ↔ canonicalClassAbove ⟨n, After c w⟩ q :=
  (canonical_basepoint ⟨n, Before c w⟩ knot (sourceMark c w) q).symm.trans
    ((canonicalAboveAt_rotate c w knot q).trans
      (canonical_basepoint ⟨n, After c w⟩ ((knot_rotate c w).mp knot) (original _) q))

variable {c w}

/-- The cycling constructor of `MarkovStep` preserves the reduced
Bar–Natan canonical quantum filtration on knot braids. -/
theorem canonical_cycle (u v : BraidWord n) (knot : IsKnot ⟨n, u ++ v⟩) (q : Int) :
    canonicalClassAbove ⟨n, u ++ v⟩ q ↔ canonicalClassAbove ⟨n, v ++ u⟩ q := by
  induction u generalizing v with
  | nil => simp
  | cons c u ih =>
    have knot' : IsKnot ⟨n, Before c (u ++ v)⟩ := knot
    have moved := (knot_rotate c (u ++ v)).mp knot'
    have next : IsKnot ⟨n, u ++ (v ++ [c])⟩ := by simpa only [After, List.append_assoc] using moved
    have rest := ih (v ++ [c]) next
    have first := canonical_rotate c (u ++ v) knot' q
    simp only [Before, After, List.append_assoc] at first rest
    exact first.trans rest

end

end Jones.Khovanov.BarNatanCycling
