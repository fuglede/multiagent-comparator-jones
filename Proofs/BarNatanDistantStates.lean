import Proofs.BarNatanDistantCodes
import Proofs.BarNatanBasepointGeometry
import Proofs.SmoothingBlockColors

/-! Enhanced states across distant commutation. -/

namespace Jones.Khovanov.BarNatanDistant

open ComponentGraph ConcreteCube ResolutionComponents ChainBasis SmoothingBlockReduction
open CutPermutation (Coloring)
open BarNatanBasepointCube

noncomputable section

variable {n : Nat}

private theorem color_skip {u : BraidWord n} (s : State u) (k : Fin u.length) (j : Nat) (hj : j ≤ n)
    (lo : j ≠ u[k.val].index.val) (hi : j ≠ u[k.val].index.val+1) :
    s.color (k.val,j) = s.color (k.val+1,j) := by
  have atRow := BarNatanColoring.rows_lookup u s.bits k
  let r := (u[k.val].index,BarNatanColoring.route u[k.val].sign (s.bits k))
  have here : (r,k.val) ∈ (rows u s.bits).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr atRow
  apply s.colored (.edge (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(r,k.val),here,?_⟩)))
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [lo,hi]⟩,rfl⟩

variable (c d : Crossing n) (w : BraidWord n) (apart : c.index.val+1 < d.index.val)

private abbrev leftBlock (bits : Fin (Before c d w).length → Bool) : Rows n :=
  [(c.index,firstRoute c d w bits),(d.index,secondRoute c d w bits)]

private abbrev rightBlock (bits : Fin (Before c d w).length → Bool) : Rows n :=
  [(d.index,secondRoute c d w bits),(c.index,firstRoute c d w bits)]

private abbrev leftRed (bits : Fin (Before c d w).length → Bool) :=
  DistantSmoothing.leftReduction c.index d.index apart (firstRoute c d w bits) (secondRoute c d w bits)

private abbrev rightRed (bits : Fin (Before c d w).length → Bool) :=
  DistantSmoothing.rightReduction c.index d.index apart (firstRoute c d w bits) (secondRoute c d w bits)

private def moveColor (bits : Fin (Before c d w).length → Bool) (u : Vertex → Bool) : Vertex → Bool :=
  (rightRed c d w apart bits).copyColor (leftBlock c d w bits) u

private def unmoveColor (bits : Fin (Before c d w).length → Bool) (u : Vertex → Bool) : Vertex → Bool :=
  (leftRed c d w apart bits).copyColor (rightBlock c d w bits) u

private theorem left_colored (s : State (Before c d w)) :
    Coloring (closedEdges (leftBlock c d w s.bits ++ tailRows c d w s.bits)) s.color := by
  rw [← rows_before]; exact s.colored

private theorem right_colored (t : State (After c d w)) :
    Coloring (closedEdges (rightBlock c d w (swapBits t.bits) ++ tailRows c d w (swapBits t.bits))) t.color := by
  rw [← rows_after, swapBits_twice]; exact t.colored

private theorem moveColor_colored (s : State (Before c d w)) :
    Coloring (closedEdges (rows (After c d w) (swapBits s.bits))) (moveColor c d w apart s.bits s.color) := by
  rw [rows_after]
  exact (leftRed c d w apart s.bits).copyColor_colored (rightRed c d w apart s.bits) _ (left_colored c d w s)

private theorem unmoveColor_colored (t : State (After c d w)) :
    Coloring (closedEdges (rows (Before c d w) (swapBits t.bits))) (unmoveColor c d w apart (swapBits t.bits) t.color) := by
  rw [rows_before]
  exact (rightRed c d w apart (swapBits t.bits)).copyColor_colored (leftRed c d w apart (swapBits t.bits)) _ (right_colored c d w t)

/-- Exchange distant crossings with the mark fixed on the top boundary. -/
def forward (s : State (Before c d w)) : State (After c d w) :=
  stateOfColor (swapBits s.bits) (moveColor c d w apart s.bits s.color) (moveColor_colored c d w apart s)

def backward (t : State (After c d w)) : State (Before c d w) :=
  stateOfColor (swapBits t.bits) (unmoveColor c d w apart (swapBits t.bits) t.color) (unmoveColor_colored c d w apart t)

@[simp] theorem forward_bits (s : State (Before c d w)) : (forward c d w apart s).bits = swapBits s.bits := rfl

@[simp] theorem backward_bits (t : State (After c d w)) : (backward c d w apart t).bits = swapBits t.bits := rfl

private theorem forward_color (s : State (Before c d w)) {x : Vertex} (hx : x ∈ closedVertices n (After c d w).length) :
    (forward c d w apart s).color x = moveColor c d w apart s.bits s.color x := by
  have atMark : moveColor c d w apart s.bits s.color mark = true := by
    change moveColor c d w apart s.bits s.color (0,0) = true
    rw [moveColor, Reduction.copyColor_top _ _ _ (by omega)]
    exact s.marked
  have read := stateOfColor_relabeled (original (After c d w)) ⟨x,hx⟩ (swapBits s.bits)
    (moveColor c d w apart s.bits s.color) (moveColor_colored c d w apart s) atMark
  rw [relabeled_original] at read
  exact read

private theorem backward_color (t : State (After c d w)) {x : Vertex} (hx : x ∈ closedVertices n (Before c d w).length) :
    (backward c d w apart t).color x = unmoveColor c d w apart (swapBits t.bits) t.color x := by
  have atMark : unmoveColor c d w apart (swapBits t.bits) t.color mark = true := by
    change unmoveColor c d w apart (swapBits t.bits) t.color (0,0) = true
    rw [unmoveColor, Reduction.copyColor_top _ _ _ (by omega)]
    exact t.marked
  have read := stateOfColor_relabeled (original (Before c d w)) ⟨x,hx⟩ (swapBits t.bits)
    (unmoveColor c d w apart (swapBits t.bits) t.color) (unmoveColor_colored c d w apart t) atMark
  rw [relabeled_original] at read
  exact read

private theorem block_length (bits : Fin (Before c d w).length → Bool) :
    (leftBlock c d w bits).length + (tailRows c d w bits).length = (Before c d w).length := by
  simp [Before] <;> omega

@[simp] theorem backward_forward (s : State (Before c d w)) : backward c d w apart (forward c d w apart s) = s := by
  apply State.ext_by_bits_color (by simp)
  funext x
  by_cases hx : x ∈ closedVertices n (Before c d w).length
  · rw [backward_color c d w apart _ hx, forward_bits, swapBits_twice]
    have grid : x ∈ closedVertices n ((leftBlock c d w s.bits).length + (tailRows c d w s.bits).length) := by
      rwa [block_length]
    exact (leftRed c d w apart s.bits).copyColor_roundtrip (rightRed c d w apart s.bits) _ (left_colored c d w s)
      (fun x hx => forward_color c d w apart s (by
        change x ∈ closedVertices n ((leftBlock c d w s.bits).length + (tailRows c d w s.bits).length) at hx
        rw [block_length] at hx
        exact hx)) grid
  · rw [(backward c d w apart (forward c d w apart s)).padding _ hx, s.padding _ hx]

@[simp] theorem forward_backward (t : State (After c d w)) : forward c d w apart (backward c d w apart t) = t := by
  apply State.ext_by_bits_color (by simp)
  funext x
  by_cases hx : x ∈ closedVertices n (After c d w).length
  · rw [forward_color c d w apart _ hx, backward_bits]
    have grid : x ∈ closedVertices n ((rightBlock c d w (swapBits t.bits)).length + (tailRows c d w (swapBits t.bits)).length) := by
      rwa [show (rightBlock c d w (swapBits t.bits)).length = (leftBlock c d w (swapBits t.bits)).length from rfl, block_length]
    exact (rightRed c d w apart (swapBits t.bits)).copyColor_roundtrip (leftRed c d w apart (swapBits t.bits)) _ (right_colored c d w t)
      (fun x hx => backward_color c d w apart t (by simpa only [block_length] using hx)) grid
  · rw [(forward c d w apart (backward c d w apart t)).padding _ hx, t.padding _ hx]

private theorem forward_top (s : State (Before c d w)) (j : Nat) (hj : j ≤ n) :
    (forward c d w apart s).color (0,j) = s.color (0,j) := by
  rw [forward_color c d w apart s (mem_closedVertices.mpr ⟨by omega,hj⟩), moveColor, Reduction.copyColor_top _ _ _ hj]

private theorem forward_tail (s : State (Before c d w)) (r j : Nat) (hr : 2 ≤ r)
    (hr' : r ≤ (Before c d w).length) (hj : j ≤ n) :
    (forward c d w apart s).color (r,j) = s.color (r,j) := by
  rw [forward_color c d w apart s (mem_closedVertices.mpr ⟨hr',hj⟩), moveColor]
  have height : r = (rightBlock c d w s.bits).length + (r-2) := by change r = 2 + (r-2); omega
  conv => lhs; rw [height]
  rw [Reduction.copyColor_tail _ _ _ _ hj]
  have eq : (leftBlock c d w s.bits).length + (r-2) = r := height.symm
  rw [eq]

private def sourceVertex (c : Crossing n) (x : Vertex) : Vertex :=
  if x.1 = 1 then (if x.2 = c.index.val ∨ x.2 = c.index.val+1 then 0 else 2,x.2) else x

/-- The vertex color transport is independent of the two smoothing choices. -/
private theorem forward_uses_sourceVertex (s : State (Before c d w)) {x : Vertex}
    (hx : x ∈ closedVertices n (After c d w).length) : (forward c d w apart s).color x = s.color (sourceVertex c x) := by
  rcases x with ⟨r,j⟩
  obtain ⟨hr,hj⟩ := mem_closedVertices.mp hx
  rcases r with _ | _ | r
  · exact forward_top c d w apart s j hj
  · by_cases touches : j = c.index.val ∨ j = c.index.val+1
    · have lo : j ≠ ((After c d w)[(0 : Fin (After c d w).length).val]).index.val := by
        change j ≠ d.index.val; omega
      have hi : j ≠ ((After c d w)[(0 : Fin (After c d w).length).val]).index.val+1 := by
        change j ≠ d.index.val+1; omega
      have color := color_skip (forward c d w apart s) 0 j hj lo hi
      change (forward c d w apart s).color (0,j) = (forward c d w apart s).color (1,j) at color
      simp only [sourceVertex, ↓reduceIte, touches]
      exact color.symm.trans (forward_top c d w apart s j hj)
    · have lo : j ≠ ((After c d w)[(1 : Fin (After c d w).length).val]).index.val := by
        change j ≠ c.index.val; exact fun h => touches (.inl h)
      have hi : j ≠ ((After c d w)[(1 : Fin (After c d w).length).val]).index.val+1 := by
        change j ≠ c.index.val+1; exact fun h => touches (.inr h)
      have color := color_skip (forward c d w apart s) 1 j hj lo hi
      change (forward c d w apart s).color (1,j) = (forward c d w apart s).color (2,j) at color
      simp only [sourceVertex, ↓reduceIte, touches]
      exact color.trans (forward_tail c d w apart s 2 j (by decide) (by simp [Before]) hj)
  · exact forward_tail c d w apart s (r+2) j (by omega) hr hj

include apart in
private theorem left_col_skip (s : State (Before c d w)) (j : Nat) (hj : j ≤ n)
    (active : j = c.index.val ∨ j = c.index.val+1) : s.color (1,j) = s.color (2,j) :=
  color_skip s 1 j hj (by change j ≠ d.index.val; omega) (by change j ≠ d.index.val+1; omega)

include apart in
private theorem right_col_skip (s : State (Before c d w)) (j : Nat) (hj : j ≤ n)
    (active : j = d.index.val ∨ j = d.index.val+1) : s.color (0,j) = s.color (1,j) :=
  color_skip s 0 j hj (by change j ≠ c.index.val; omega) (by change j ≠ c.index.val+1; omega)

/-- Swapping distant crossings transports the free-coordinate test. -/
theorem forward_free (s : State (Before c d w)) (k : Fin (Before c d w).length) :
    BarNatanColoring.free (After c d w) (forward c d w apart s).color (swapIndex k) =
      BarNatanColoring.free (Before c d w) s.color k := by
  have src := ((BarNatanColoring.coloring_iff_rows (Before c d w) s.bits s.color).mp s.colored).2 k
  have dst := ((BarNatanColoring.coloring_iff_rows (After c d w) (forward c d w apart s).bits _).mp
    (forward c d w apart s).colored).2 (swapIndex k)
  apply Bool.eq_iff_iff.mpr
  rw [BarNatanColoring.free_iff_all_equal _ _ _ src, BarNatanColoring.free_iff_all_equal _ _ _ dst, swapCrossing]
  revert src dst
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) k
  · intro _ _
    let i := c.index.val
    have bound := c.index.isLt
    change (forward c d w apart s).color (1,i) = (forward c d w apart s).color (2,i+1) ↔
      s.color (0,i) = s.color (1,i+1)
    have start := forward_uses_sourceVertex c d w apart s (x := (1,i)) (mem_closedVertices.mpr ⟨by simp [After],by omega⟩)
    have start' : (forward c d w apart s).color (1,i) = s.color (0,i) := by
      simpa [sourceVertex, i] using start
    rw [start', forward_tail c d w apart s 2 (i+1) (by decide) (by simp [Before]) (by omega),
      left_col_skip c d w apart s (i+1) (by omega) (.inr rfl)]
  · intro _ _
    let i := d.index.val
    have bound := d.index.isLt
    change (forward c d w apart s).color (0,i) = (forward c d w apart s).color (1,i+1) ↔
      s.color (1,i) = s.color (2,i+1)
    have endAt := forward_uses_sourceVertex c d w apart s (x := (1,i+1)) (mem_closedVertices.mpr ⟨by simp [After],by omega⟩)
    have ne0 : i+1 ≠ c.index.val := by dsimp [i]; omega
    have ne1 : i+1 ≠ c.index.val+1 := by dsimp [i]; omega
    have end' : (forward c d w apart s).color (1,i+1) = s.color (2,i+1) := by
      have no : ¬ (i+1 = c.index.val ∨ i+1 = c.index.val+1) := fun h => h.elim ne0 ne1
      simpa only [sourceVertex, Prod.fst, Prod.snd, ↓reduceIte, no] using endAt
    rw [forward_top c d w apart s i (by omega), end', right_col_skip c d w apart s i (by omega) (.inl rfl)]
  · intro _ _
    rw [swapIndex_tail]
    let j := (Before c d w)[r.succ.succ.val].index.val
    have columnBound := (Before c d w)[r.succ.succ.val].index.isLt
    have rowBound := r.isLt
    have beforeLen : (Before c d w).length = w.length+2 := rfl
    change (forward c d w apart s).color (r.val+2,j) = (forward c d w apart s).color (r.val+2+1,j+1) ↔
      s.color (r.val+2,j) = s.color (r.val+2+1,j+1)
    rw [forward_tail c d w apart s _ _ (by omega) (by omega) (by exact Nat.le_of_lt columnBound),
      forward_tail c d w apart s _ _ (by omega) (by omega) (by exact columnBound)]

/-- Swapping distant crossings commutes with the free coordinate updates. -/
theorem forward_setState (s : State (Before c d w)) (k : Fin (Before c d w).length) (v : Bool) :
    forward c d w apart (BarNatan.setState s k v) = BarNatan.setState (forward c d w apart s) (swapIndex k) v := by
  by_cases allowed : BarNatanColoring.free (Before c d w) s.color k = true
  · have targetAllowed := (forward_free c d w apart s k).trans allowed
    apply State.ext_by_bits_color
    · funext j
      change (BarNatan.setState s k v).bits (swapIndex j) = (BarNatan.setState (forward c d w apart s) (swapIndex k) v).bits j
      by_cases same : j = swapIndex k
      · subst j
        rw [swapIndex_twice, BarNatan.setState_bits_at _ _ _ allowed, BarNatan.setState_bits_at _ _ _ targetAllowed]
      · have other : swapIndex j ≠ k := fun he => same (by simpa only [swapIndex_twice] using congrArg swapIndex he)
        rw [BarNatan.setState_bits_other _ _ other, BarNatan.setState_bits_other _ _ same]
        rfl
    · funext x
      rw [BarNatan.setState_color]
      by_cases hx : x ∈ closedVertices n (After c d w).length
      · rw [forward_uses_sourceVertex c d w apart _ hx, forward_uses_sourceVertex c d w apart _ hx, BarNatan.setState_color]
      · rw [(forward c d w apart (BarNatan.setState s k v)).padding _ hx, (forward c d w apart s).padding _ hx]
  · have targetBlocked : ¬BarNatanColoring.free (After c d w) (forward c d w apart s).color (swapIndex k) = true :=
      fun h => allowed ((forward_free c d w apart s k).symm.trans h)
    simp [BarNatan.setState, allowed, targetBlocked]

/-- The state bijection preserves the reduced quantum degree. -/
theorem forward_quantum (s : State (Before c d w)) : (forward c d w apart s).bidegree.2 = s.bidegree.2 := by
  rw [← quantumDegreeAt_original (forward c d w apart s), ← quantumDegreeAt_original s,
    quantumDegreeAt_totalWeight, quantumDegreeAt_totalWeight, relabeled_original, relabeled_original]
  have height : (forward c d w apart s).height = s.height := height_swap c d w s.bits
  rw [height, quantumShift_swap c d w]
  have weight := (leftRed c d w apart s.bits).totalWeight_copyColor (rightRed c d w apart s.bits) _
    (v := (forward c d w apart s).color) (left_colored c d w s)
    (fun x hx => forward_color c d w apart s (by
      change x ∈ closedVertices n ((leftBlock c d w s.bits).length + (tailRows c d w s.bits).length) at hx
      rw [block_length] at hx
      exact hx))
  rw [← rows_before, ← rows_after] at weight
  rw [forward_bits]
  exact congrArg (fun q => quantumShift (Before c d w) s.height + (q + 1)) weight.symm

/-- The two-state tensor coefficient is unchanged on each fiber. -/
theorem forward_coefficient {s t : State (Before c d w)} (bits : s.bits = t.bits) :
    BarNatanBasisChange.coefficient (forward c d w apart s).labels (forward c d w apart t).labels =
      BarNatanBasisChange.coefficient s.labels t.labels := by
  have sValid := ((mem_labelings_iff _ _).mp s.valid).1
  have tValid : t.labels.map Prod.fst = closedComponents (rows (Before c d w) s.bits) :=
    bits.symm ▸ ((mem_labelings_iff _ _).mp t.valid).1
  have leftValid := ((mem_labelings_iff _ _).mp (forward c d w apart s).valid).1
  have hbits : (forward c d w apart s).bits = (forward c d w apart t).bits := congrArg swapBits bits
  have rightValid : (forward c d w apart t).labels.map Prod.fst = closedComponents (rows (After c d w) (forward c d w apart s).bits) :=
    hbits.symm ▸ ((mem_labelings_iff _ _).mp (forward c d w apart t).valid).1
  have gridTest (x : Vertex) (hx : x ∈ closedVertices n ((rightBlock c d w s.bits).length + (tailRows c d w s.bits).length)) :
      x ∈ closedVertices n (After c d w).length := by
    change x ∈ closedVertices n ((leftBlock c d w s.bits).length + (tailRows c d w s.bits).length) at hx
    rw [block_length] at hx
    exact hx
  have colorT : Coloring (closedEdges (leftBlock c d w s.bits ++ tailRows c d w s.bits)) t.color := by
    rw [bits]; exact left_colored c d w t
  have agreeT (x : Vertex) (hx : x ∈ closedVertices n ((rightBlock c d w s.bits).length + (tailRows c d w s.bits).length)) :
      (forward c d w apart t).color x = moveColor c d w apart s.bits t.color x := by
    rw [forward_color c d w apart t (gridTest x hx), bits]
  have relation := (leftRed c d w apart s.bits).copyColor_relation (rightRed c d w apart s.bits) _
    (left_colored c d w s) colorT (fun x hx => forward_color c d w apart s (gridTest x hx)) agreeT
    (fun a b => BarNatanLocalAlgebra.changeBasis a b = true)
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_grid_iff _ leftValid rightValid, coefficient_grid_iff _ sValid tValid]
  rw [forward_bits, rows_after, rows_before, List.length_append, List.length_append]
  exact relation.symm

theorem forward_canonical (knot : IsKnot ⟨n, Before c d w⟩) :
    forward c d w apart (BarNatanColoring.canonical (Before c d w)) = BarNatanColoring.canonical (After c d w) := by
  apply BarNatanColoring.eq_canonical_of_knot_of_forced ⟨n, After c d w⟩ ((knot_swap c d w apart).mp knot)
  intro j
  have free := forward_free c d w apart (BarNatanColoring.canonical (Before c d w)) (swapIndex j)
  rw [swapIndex_twice, BarNatanColoring.canonical_forced] at free
  exact free

end

end Jones.Khovanov.BarNatanDistant
