import Proofs.BarNatanColoring
import Proofs.CircularSmoothingGraph

/-! Reindex crossings and cube codes when moving the first braid row to the end. -/

namespace Jones.Khovanov.BarNatanCycling

open CircularSmoothingGraph ConcreteCube ResolutionComponents

variable {n : Nat} (c : Crossing n) (w : BraidWord n)

abbrev Before := c :: w
abbrev After := w ++ [c]

def nextIndex (i : Fin (Before c w).length) : Fin (After c w).length :=
  ⟨cutRow (w.length+1) i.val, by
    rcases i with ⟨r,hr⟩
    change r < w.length + 1 at hr
    cases r <;> simp [After] <;> omega⟩

def prevIndex (i : Fin (After c w).length) : Fin (Before c w).length :=
  ⟨if i.val = w.length then 0 else i.val+1, by
    have bound := i.isLt
    simp only [After, Before, List.length_append, List.length_cons, List.length_nil] at bound ⊢
    split <;> omega⟩

@[simp] theorem prev_next (i : Fin (Before c w).length) : prevIndex c w (nextIndex c w i) = i := by
  apply Fin.ext
  rcases i with ⟨_ | r,hr⟩
  · simp [nextIndex, prevIndex]
  · have ne : r ≠ w.length := by simp only [Before, List.length_cons] at hr; omega
    simp [nextIndex, prevIndex, ne]

@[simp] theorem next_prev (i : Fin (After c w).length) : nextIndex c w (prevIndex c w i) = i := by
  apply Fin.ext
  by_cases last : i.val = w.length <;> simp [nextIndex, prevIndex, last]

@[simp] theorem crossing_prev (i : Fin (After c w).length) :
    (Before c w)[(prevIndex c w i).val] = (After c w)[i.val] := by
  have bound := i.isLt
  simp only [After, List.length_append, List.length_cons, List.length_nil] at bound
  by_cases last : i.val = w.length
  · simp [prevIndex, Before, last]
  · have lt : i.val < w.length := by omega
    simp [After, Before, prevIndex, last, List.getElem_append_left lt]

@[simp] theorem crossing_next (i : Fin (Before c w).length) :
    (After c w)[(nextIndex c w i).val] = (Before c w)[i.val] := by
  exact (crossing_prev c w (nextIndex c w i)).symm.trans
    (congrArg (fun j : Fin (Before c w).length => (Before c w)[j.val]) (prev_next c w i))

def nextBits (bits : Fin (Before c w).length → Bool) : Fin (After c w).length → Bool :=
  bits ∘ prevIndex c w

def prevBits (bits : Fin (After c w).length → Bool) : Fin (Before c w).length → Bool :=
  bits ∘ nextIndex c w

@[simp] theorem prev_nextBits (bits : Fin (Before c w).length → Bool) : prevBits c w (nextBits c w bits) = bits := by
  funext i; simp [prevBits, nextBits]

@[simp] theorem next_prevBits (bits : Fin (After c w).length → Bool) : nextBits c w (prevBits c w bits) = bits := by
  funext i; simp [prevBits, nextBits]

theorem index_perm : ((List.finRange (Before c w).length).map (nextIndex c w)).Perm
    (List.finRange (After c w).length) := by
  have nd : ((List.finRange (Before c w).length).map (nextIndex c w)).Nodup := by
    refine List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_)
    intro i j ne eq
    exact ne (by simpa only [prev_next] using congrArg (prevIndex c w) eq)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro i
  constructor
  · intro _; exact List.mem_finRange i
  · intro _; exact List.mem_map.mpr ⟨prevIndex c w i,List.mem_finRange _,next_prev c w i⟩

private theorem ofFn_rotate {α : Type} (f : Fin (Before c w).length → α) :
    List.ofFn (f ∘ prevIndex c w) = List.ofFn (fun i : Fin w.length => f i.succ) ++ [f 0] := by
  apply List.ext_getElem (by simp [After])
  intro j hj hk
  rw [List.getElem_ofFn]
  have bound : j < w.length + 1 := by simpa [After] using hj
  by_cases lt : j < w.length
  · rw [List.getElem_append_left (by simpa using lt), List.getElem_ofFn]
    have ne : j ≠ w.length := by omega
    simp [prevIndex, ne, Fin.succ]
  · have eq : j = w.length := by omega
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt lt)]
    simp [prevIndex, eq]

theorem rows_rotate (bits : Fin (Before c w).length → Bool) :
    let front := (c.index, BarNatanColoring.route c.sign (bits 0))
    let tail := rows w (fun i => bits i.succ)
    rows (Before c w) bits = front :: tail ∧ rows (After c w) (nextBits c w bits) = tail ++ [front] := by
  constructor
  · simp only [rows, orientedRows, Before, List.ofFn_succ, List.map_cons]
    rfl
  · have hreindex : atCrossing (After c w) (nextBits c w bits) = atCrossing (Before c w) bits ∘ prevIndex c w := by
      funext i
      simp [atCrossing, nextBits]
    simp only [rows, orientedRows, hreindex, ofFn_rotate, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem height_rotate (bits : Fin (Before c w).length → Bool) :
    codeHeight (nextBits c w bits) = codeHeight bits := by
  unfold codeHeight nextBits
  rw [ofFn_rotate c w bits, List.ofFn_succ]
  simp [List.countP_append, List.countP_cons, Nat.add_comm]

theorem quantumShift_rotate (height : Nat) : quantumShift (After c w) height = quantumShift (Before c w) height := by
  have perm : (After c w).Perm (Before c w) := List.perm_append_comm (l₁ := w) (l₂ := [c])
  have signs : negativeCrossings (After c w) = negativeCrossings (Before c w) :=
    (perm.filter (fun d : Crossing n => d.sign == Sign.negative)).length_eq
  unfold quantumShift homologicalDegree writhe
  rw [signs]
  simp [After, Before, List.map_append, List.sum_append, Int.add_comm]

theorem knot_rotate : IsKnot ⟨n, Before c w⟩ ↔ IsKnot ⟨n, After c w⟩ := by
  change componentCount ((Before c w).map (fun d => (d.index, .crossed))) = 1 ↔
    componentCount ((After c w).map (fun d => (d.index, .crossed))) = 1
  simp only [Before, After, List.map_cons, List.map_append, List.map_nil]
  rw [componentCount_cons_append]

/-- Moving any prefix of a braid word to the end preserves knot status. -/
theorem knot_cycle (u v : BraidWord n) : IsKnot ⟨n, u ++ v⟩ ↔ IsKnot ⟨n, v ++ u⟩ := by
  induction u generalizing v with
  | nil => simp
  | cons c u ih =>
    have first := knot_rotate c (u ++ v)
    have rest := ih (v ++ [c])
    simp only [Before, After, List.append_assoc] at first rest
    exact first.trans rest

end Jones.Khovanov.BarNatanCycling
