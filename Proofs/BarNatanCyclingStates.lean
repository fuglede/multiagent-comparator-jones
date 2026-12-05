import Proofs.BarNatanCyclingCodes
import Proofs.BarNatanBasepointGeometry

/-! Enhanced states correspond when the braid cut and its mark are moved together. -/

namespace Jones.Khovanov.BarNatanCycling

open CircularSmoothingGraph ComponentGraph ConcreteCube ResolutionComponents ChainBasis
open CutPermutation (Coloring)
open BarNatanBasepointCube

noncomputable section

variable {n : Nat} (c : Crossing n) (w : BraidWord n)

private abbrev rowCount := w.length + 1

private theorem after_length : (After c w).length = rowCount w := by simp [After]

private def gridNext (x : Grid (Before c w)) : Grid (After c w) :=
  ⟨afterCut (rowCount w) x.val,by rw [after_length]; exact afterCut_mem _ _ x.property⟩

private def gridPrev (x : Grid (After c w)) : Grid (Before c w) :=
  ⟨beforeCut (rowCount w) x.val,beforeCut_mem (rowCount w) n (by simp) (by simpa only [after_length] using x.property)⟩

/-- The vertex in the source closure that will become the target reduction mark. -/
def sourceMark : Grid (Before c w) := gridPrev c w (original (After c w))

private theorem closeNext (bits : Fin (Before c w).length → Bool) {u v : Vertex}
    (hu : u ∈ closedVertices n (rowCount w)) (hv : v ∈ closedVertices n (rowCount w)) :
    Connected (closedEdges (rows (After c w) (nextBits c w bits))) (afterCut (rowCount w) u) (afterCut (rowCount w) v) ↔
      Connected (closedEdges (rows (Before c w) bits)) u v := by
  let rest := rows w (fun i => bits i.succ)
  let first := (c.index, BarNatanColoring.route c.sign (bits 0))
  have restLength : rest.length = w.length := by simp [rest, rows]
  have hu' : u ∈ closedVertices n (rest.length + 1) := by simpa only [restLength] using hu
  have hv' : v ∈ closedVertices n (rest.length + 1) := by simpa only [restLength] using hv
  have corr := afterCut_connected_iff first rest hu' hv'
  rw [restLength] at corr
  rw [(rows_rotate c w bits).1, (rows_rotate c w bits).2]
  exact corr

private theorem closePrev (bits : Fin (Before c w).length → Bool) {u v : Vertex}
    (hu : u ∈ closedVertices n (rowCount w)) (hv : v ∈ closedVertices n (rowCount w)) :
    Connected (closedEdges (rows (After c w) (nextBits c w bits))) u v →
      Connected (closedEdges (rows (Before c w) bits)) (beforeCut (rowCount w) u) (beforeCut (rowCount w) v) := by
  let rest := rows w (fun i => bits i.succ)
  let first := (c.index, BarNatanColoring.route c.sign (bits 0))
  have restLength : rest.length = w.length := by simp [rest, rows]
  have hu' : u ∈ closedVertices n (rest.length + 1) := by simpa only [restLength] using hu
  have hv' : v ∈ closedVertices n (rest.length + 1) := by simpa only [restLength] using hv
  have corr := beforeCut_connected first rest hu' hv'
  rw [restLength] at corr
  rw [(rows_rotate c w bits).1, (rows_rotate c w bits).2]
  exact corr

private def forwardColor (s : State (Before c w)) (v : Vertex) : Bool :=
  vertexColor (relabeled (sourceMark c w) s) (beforeCut (rowCount w) v)

private def backwardColor (s : State (After c w)) (v : Vertex) : Bool :=
  s.color (afterCut (rowCount w) v)

private theorem forwardColor_colored (s : State (Before c w)) :
    Coloring (closedEdges (rows (After c w) (nextBits c w s.bits))) (forwardColor c w s) := by
  intro u v path
  apply relabeled_colored (sourceMark c w) s
  apply path.map (beforeCut (rowCount w)) _ _
  intro e he
  obtain ⟨hu,hv⟩ := closedEdges_endpoints he
  exact closePrev c w s.bits (by simpa [rows, after_length] using hu)
    (by simpa [rows, after_length] using hv) (.edge he)

private theorem backwardColor_colored (s : State (After c w)) :
    Coloring (closedEdges (rows (Before c w) (prevBits c w s.bits))) (backwardColor c w s) := by
  intro u v path
  apply s.colored
  apply path.map (afterCut (rowCount w)) _ _
  intro e he
  obtain ⟨hu,hv⟩ := closedEdges_endpoints he
  have corr := (closeNext c w (prevBits c w s.bits) (by simpa [rows, Before] using hu)
    (by simpa [rows, Before] using hv)).mpr (Connected.edge he)
  simpa only [next_prevBits] using corr

/-- Transport the state with the source mark interpreted at `sourceMark`. -/
def nextState (s : State (Before c w)) : State (After c w) :=
  stateOfColor (nextBits c w s.bits) (forwardColor c w s) (forwardColor_colored c w s)

def prevState (s : State (After c w)) : State (Before c w) :=
  stateOfColor (prevBits c w s.bits) (backwardColor c w s) (backwardColor_colored c w s)

@[simp] theorem nextState_bits (s : State (Before c w)) : (nextState c w s).bits = nextBits c w s.bits := rfl

@[simp] theorem prevState_bits (s : State (After c w)) : (prevState c w s).bits = prevBits c w s.bits := rfl

private theorem nextState_color (s : State (Before c w)) (v : Grid (After c w)) :
    (nextState c w s).color v.val = forwardColor c w s v.val := by
  have marked : forwardColor c w s mark = true := relabeled_marked (sourceMark c w) s
  have h := stateOfColor_relabeled (original (After c w)) v (nextBits c w s.bits) (forwardColor c w s)
    (forwardColor_colored c w s) marked
  rw [relabeled_original] at h
  exact h

private theorem sourceMark_image : afterCut (rowCount w) (sourceMark c w).val = mark := by
  have grid : mark ∈ closedVertices n (rowCount w) := by simp [mark, mem_closedVertices]
  change afterCut (rowCount w) (beforeCut (rowCount w) mark) = mark
  rw [after_before _ _ (by simp) grid]
  exact wrapVertex_top _ _

private theorem prevState_color (s : State (After c w)) (v : Grid (Before c w)) :
    vertexColor (relabeled (sourceMark c w) (prevState c w s)) v.val = backwardColor c w s v.val := by
  have marked : backwardColor c w s (sourceMark c w).val = true := by
    rw [backwardColor, sourceMark_image]
    exact s.marked
  exact stateOfColor_relabeled (sourceMark c w) v (prevBits c w s.bits) (backwardColor c w s)
    (backwardColor_colored c w s) marked

theorem nextState_transport (s : State (Before c w)) (u : Grid (Before c w)) :
    (nextState c w s).color (afterCut (rowCount w) u.val) = vertexColor (relabeled (sourceMark c w) s) u.val := by
  have measured := nextState_color c w s (gridNext c w u)
  change (nextState c w s).color (afterCut (rowCount w) u.val) =
    vertexColor (relabeled (sourceMark c w) s) (beforeCut (rowCount w) (afterCut (rowCount w) u.val)) at measured
  rw [before_after (rowCount w) n (by simp) (show u.val ∈ closedVertices n (rowCount w) from u.property)] at measured
  have path := wrapVertex_connected (rows (Before c w) s.bits) (by simpa [rows] using u.property)
  have same := relabeled_colored (sourceMark c w) s path
  have lengthEq : (rows (Before c w) s.bits).length = rowCount w := by simp [rows, Before]
  rw [lengthEq] at same
  exact measured.trans same.symm

@[simp] theorem prev_nextState (s : State (Before c w)) : prevState c w (nextState c w s) = s := by
  apply ext_by_relabeled (sourceMark c w)
  · simp
  · intro u
    exact (prevState_color c w (nextState c w s) u).trans (nextState_transport c w s u)

@[simp] theorem next_prevState (s : State (After c w)) : nextState c w (prevState c w s) = s := by
  apply ext_by_relabeled (original (After c w))
  · simp
  · intro u
    simp only [relabeled_original]
    change (nextState c w (prevState c w s)).color u.val = s.color u.val
    rw [nextState_color c w (prevState c w s) u]
    change vertexColor (relabeled (sourceMark c w) (prevState c w s)) (gridPrev c w u).val = s.color u.val
    rw [prevState_color c w s (gridPrev c w u)]
    change s.color (afterCut (rowCount w) (beforeCut (rowCount w) u.val)) = s.color u.val
    have onGrid : u.val ∈ closedVertices n (rowCount w) := by simpa only [after_length] using u.property
    rw [after_before _ _ (by simp) onGrid]
    have he := s.colored (wrapVertex_connected (rows (After c w) s.bits) (by simpa [rows] using u.property))
    have lengthEq : (rows (After c w) s.bits).length = rowCount w := by simp [rows]
    rw [lengthEq] at he
    exact he.symm

private theorem same_vertex_color (s : State (Before c w)) (u : Grid (Before c w)) (v : Grid (After c w))
    (position : afterCut (rowCount w) u.val = wrapVertex (rowCount w) v.val) :
    (nextState c w s).color v.val = vertexColor (relabeled (sourceMark c w) s) u.val := by
  have closed := (nextState c w s).colored (wrapVertex_connected (rows (After c w) (nextState c w s).bits)
    (by simpa [rows] using v.property))
  have lengthEq : (rows (After c w) (nextState c w s).bits).length = rowCount w := by simp [rows]
  rw [lengthEq, ← position] at closed
  exact closed.trans (nextState_transport c w s u)

/-- The diagonal differential has the same free coordinates under cycling. -/
theorem nextState_free (s : State (Before c w)) (i : Fin (Before c w).length) :
    BarNatanColoring.free (After c w) (nextState c w s).color (nextIndex c w i) =
      BarNatanColoring.free (Before c w) s.color i := by
  let j := nextIndex c w i
  let d := (Before c w)[i.val].index
  have input := ((BarNatanColoring.coloring_iff_rows (Before c w) s.bits _).mp
    (relabeled_colored (sourceMark c w) s)).2 i
  have output := ((BarNatanColoring.coloring_iff_rows (After c w) (nextState c w s).bits _).mp
    (nextState c w s).colored).2 j
  have ir : i.val < rowCount w := i.isLt
  have jr := j.isLt
  have di := d.isLt
  let left : Grid (Before c w) := ⟨(i.val,d.val),mem_closedVertices.mpr ⟨by omega,by omega⟩⟩
  let right : Grid (Before c w) := ⟨(i.val+1,d.val+1),mem_closedVertices.mpr ⟨by omega,by omega⟩⟩
  let left' : Grid (After c w) := ⟨(j.val,d.val),mem_closedVertices.mpr ⟨by omega,by omega⟩⟩
  let right' : Grid (After c w) := ⟨(j.val+1,d.val+1),mem_closedVertices.mpr ⟨by omega,by omega⟩⟩
  have lc := same_vertex_color c w s left left' (afterCut_rowStart _ _ _ ir)
  have rc := same_vertex_color c w s right right' (afterCut_rowEnd _ _ _ ir)
  rw [← relabeled_free (sourceMark c w) s i]
  apply Bool.eq_iff_iff.mpr
  change BarNatanColoring.free (After c w) (nextState c w s).color j = true ↔ _
  rw [BarNatanColoring.free_iff_all_equal _ _ _ output, BarNatanColoring.free_iff_all_equal _ _ _ input]
  have cross : (After c w)[j.val] = (Before c w)[i.val] := crossing_next c w i
  rw [cross]
  change (nextState c w s).color left'.val = (nextState c w s).color right'.val ↔
    vertexColor (relabeled (sourceMark c w) s) left.val = vertexColor (relabeled (sourceMark c w) s) right.val
  rw [lc, rc]

/-- Reindexing commutes with the free state updates in the differential. -/
theorem nextState_setState (s : State (Before c w)) (i : Fin (Before c w).length) (value : Bool) :
    nextState c w (BarNatan.setState s i value) = BarNatan.setState (nextState c w s) (nextIndex c w i) value := by
  by_cases allowed : BarNatanColoring.free (Before c w) s.color i = true
  · have targetAllowed := (nextState_free c w s i).trans allowed
    apply ext_by_relabeled (original (After c w))
    · funext j
      change (BarNatan.setState s i value).bits (prevIndex c w j) =
        (BarNatan.setState (nextState c w s) (nextIndex c w i) value).bits j
      by_cases same : j = nextIndex c w i
      · subst j
        rw [prev_next, BarNatan.setState_bits_at _ _ _ allowed, BarNatan.setState_bits_at _ _ _ targetAllowed]
      · have other : prevIndex c w j ≠ i := fun h => same (by
          have eq := congrArg (nextIndex c w) h
          simpa only [next_prev] using eq)
        rw [BarNatan.setState_bits_other _ _ other, BarNatan.setState_bits_other _ _ same]
        rfl
    · intro v
      simp only [relabeled_original]
      change (nextState c w (BarNatan.setState s i value)).color v.val =
        (BarNatan.setState (nextState c w s) (nextIndex c w i) value).color v.val
      rw [BarNatan.setState_color, nextState_color c w _ v, nextState_color c w s v]
      exact relabeled_setState_color (sourceMark c w) (gridPrev c w v) s i value
  · have targetBlocked : ¬BarNatanColoring.free (After c w) (nextState c w s).color (nextIndex c w i) = true :=
      fun h => allowed ((nextState_free c w s i).symm.trans h)
    simp [BarNatan.setState, allowed, targetBlocked]

/-- Rotation preserves the quantum degree when the reduction mark moves with the cut. -/
theorem nextState_quantum (s : State (Before c w)) :
    quantumDegreeAt (original (After c w)) (nextState c w s) = quantumDegreeAt (sourceMark c w) s := by
  rw [quantumDegreeAt_totalWeight, quantumDegreeAt_totalWeight, relabeled_original]
  have height : (nextState c w s).height = s.height := height_rotate c w s.bits
  rw [height, quantumShift_rotate c w]
  congr 2
  change ResolutionLabelDegree.totalWeight (closedComponents (rows (After c w) (nextBits c w s.bits)))
      (nextState c w s).color = _
  let rest := rows w (fun i => s.bits i.succ)
  let first := (c.index, BarNatanColoring.route c.sign (s.bits 0))
  have restLength : rest.length = w.length := by simp [rest, rows]
  have rotation := rows_rotate c w s.bits
  have color : Coloring (closedEdges (rest ++ [first])) (nextState c w s).color := by
    rw [← rotation.2]
    exact (nextState c w s).colored
  have weight := totalWeight_afterCut first rest (vertexColor (relabeled (sourceMark c w) s))
    (nextState c w s).color color
  rw [restLength] at weight
  rw [rotation.1, rotation.2]
  exact (weight (fun v hv => (nextState_transport c w s ⟨v,hv⟩).symm)).symm

/-- Rotation preserves the two-state tensor coefficient on each cube fiber. -/
theorem nextState_coefficient {s t : State (Before c w)} (bits : s.bits = t.bits) :
    BarNatanBasisChange.coefficient (nextState c w s).labels (nextState c w t).labels =
      BarNatanBasisChange.coefficient (relabeled (sourceMark c w) s) (relabeled (sourceMark c w) t) := by
  have sourceS := ((BarNatanBasepointTensor.mem_labelingsAt_iff _ _ _).mp (relabeled_valid (sourceMark c w) s)).1
  have sourceT : (relabeled (sourceMark c w) t).map Prod.fst = closedComponents (rows (Before c w) s.bits) :=
    bits.symm ▸ ((BarNatanBasepointTensor.mem_labelingsAt_iff _ _ _).mp (relabeled_valid (sourceMark c w) t)).1
  have targetBits : (nextState c w s).bits = (nextState c w t).bits := congrArg (nextBits c w) bits
  have targetS := ((mem_labelings_iff _ _).mp (nextState c w s).valid).1
  have targetT : (nextState c w t).labels.map Prod.fst = closedComponents (rows (After c w) (nextState c w s).bits) :=
    targetBits.symm ▸ ((mem_labelings_iff _ _).mp (nextState c w t).valid).1
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_grid_iff _ targetS targetT, coefficient_grid_iff _ sourceS sourceT]
  constructor
  · intro test u hu
    let v : Grid (Before c w) := ⟨u,by simpa [rows] using hu⟩
    have grid : afterCut (rowCount w) u ∈ closedVertices n (After c w).length := (gridNext c w v).property
    have h := test (afterCut (rowCount w) u) (by simpa [rows] using grid)
    change BarNatanLocalAlgebra.changeBasis ((nextState c w s).color (afterCut (rowCount w) v.val))
      ((nextState c w t).color (afterCut (rowCount w) v.val)) = true at h
    rw [nextState_transport c w s v, nextState_transport c w t v] at h
    exact h
  · intro test u hu
    let v : Grid (After c w) := ⟨u,by simpa [rows] using hu⟩
    have grid : beforeCut (rowCount w) u ∈ closedVertices n (Before c w).length := (gridPrev c w v).property
    have h := test (beforeCut (rowCount w) u) (by simpa [rows] using grid)
    change BarNatanLocalAlgebra.changeBasis ((nextState c w s).color v.val) ((nextState c w t).color v.val) = true
    rw [nextState_color c w s v, nextState_color c w t v]
    exact h

theorem nextState_canonical (knot : IsKnot ⟨n, Before c w⟩) :
    nextState c w (BarNatanColoring.canonical (Before c w)) = BarNatanColoring.canonical (After c w) := by
  apply BarNatanColoring.eq_canonical_of_knot_of_forced ⟨n, After c w⟩ ((knot_rotate c w).mp knot)
  intro j
  have free := nextState_free c w (BarNatanColoring.canonical (Before c w)) (prevIndex c w j)
  rw [next_prev, BarNatanColoring.canonical_forced] at free
  exact free

end

end Jones.Khovanov.BarNatanCycling
