import Proofs.BarNatanBasepointCube

/-! Read relative-mark states from vertex colorings and compare their circle weights. -/

namespace Jones.Khovanov.BarNatanBasepointCube

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents
open CutPermutation (Coloring)
open BarNatanBasepointTensor (degreeAt mem_labelingsAt_iff moveMark_circles)

noncomputable section

variable {n : Nat} {w : BraidWord n}

private def normalize (w : BraidWord n) (color : Vertex → Bool) (x : Vertex) : Bool :=
  if x ∈ closedVertices n w.length then if color mark then color x else !color x else false

private theorem normalize_grid (x : Grid w) (color : Vertex → Bool) :
    normalize w color x.val = if color mark then color x.val else !color x.val := by
  simp [normalize, x.property]

private theorem normalize_coloring (bits : Fin w.length → Bool) {color : Vertex → Bool}
    (consistent : Coloring (closedEdges (rows w bits)) color) :
    Coloring (closedEdges (rows w bits)) (normalize w color) := by
  intro u v path
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @edge u v h =>
    obtain ⟨hu,hv⟩ := closedEdges_endpoints h
    have gu : u ∈ closedVertices n w.length := by simpa [rows] using hu
    have gv : v ∈ closedVertices n w.length := by simpa [rows] using hv
    have equal : color u = color v := consistent (.edge h)
    simp only [normalize, gu, gv, ↓reduceIte, equal]

private theorem normalize_mark (w : BraidWord n) (color : Vertex → Bool) : normalize w color mark = true := by
  rw [show normalize w color mark = _ from normalize_grid (original w) color]
  change (if color mark then color mark else !color mark) = true
  cases color mark <;> rfl

/-- Read a vertex coloring into the common state indexing. The input need
only have a fixed value at the chosen mark when interpreting it there. -/
def stateOfColor (bits : Fin w.length → Bool) (color : Vertex → Bool)
    (consistent : Coloring (closedEdges (rows w bits)) color) : State w :=
  ⟨bits, readColor (closedComponents (rows w bits)) (normalize w color),
    readColor_mem _ (fun h => normalize_coloring bits consistent h) (normalize_mark w color)⟩

@[simp] theorem stateOfColor_bits (bits : Fin w.length → Bool) (color : Vertex → Bool) (consistent) :
    (stateOfColor bits color consistent).bits = bits := rfl

private theorem stateOfColor_color (bits : Fin w.length → Bool) (color : Vertex → Bool) (consistent) :
    (stateOfColor bits color consistent).color = normalize w color := by
  apply vertexColor_readColor _ (fun h => normalize_coloring bits consistent h) (normalize_mark w color)
  intro x outside
  have h : x ∉ closedVertices n w.length := by simpa [rows] using outside
  simp [normalize, h]

theorem stateOfColor_relabeled (x y : Grid w) (bits : Fin w.length → Bool) (color : Vertex → Bool)
    (consistent : Coloring (closedEdges (rows w bits)) color) (marked : color x.val = true) :
    vertexColor (relabeled x (stateOfColor bits color consistent)) y.val = color y.val := by
  rw [relabeled_color, stateOfColor_color, normalize_grid, normalize_grid, marked]
  cases color mark <;> simp

theorem ext_by_relabeled {s t : State w} (x : Grid w) (bits : s.bits = t.bits)
    (agree : ∀ y : Grid w, vertexColor (relabeled x s) y.val = vertexColor (relabeled x t) y.val) : s = t := by
  apply State.ext_by_bits_color bits
  funext y
  have selected := agree (original w)
  rw [relabeled_color, relabeled_color] at selected
  change (if s.color x.val then s.color mark else !s.color mark) =
    (if t.color x.val then t.color mark else !t.color mark) at selected
  rw [s.marked, t.marked] at selected
  have choice : s.color x.val = t.color x.val := by simpa using selected
  by_cases onGrid : y ∈ closedVertices n w.length
  · have eq := agree ⟨y,onGrid⟩
    rw [relabeled_color, relabeled_color, choice] at eq
    cases h : t.color x.val <;> simpa [h] using eq
  · rw [s.padding y onGrid, t.padding y onGrid]

theorem ext_by_grid {s t : State w} (bits : s.bits = t.bits)
    (agrees : ∀ x ∈ closedVertices n w.length, s.color x = t.color x) : s = t := by
  apply State.ext_by_bits_color bits
  funext x
  by_cases onGrid : x ∈ closedVertices n w.length
  · exact agrees x onGrid
  · rw [s.padding x onGrid, t.padding x onGrid]

private theorem at_weight (marked : List Vertex) (cs : Components) (nd : cs.Nodup) (inCs : marked ∈ cs)
    {l : Labeling} (valid : l ∈ BarNatanBasepointTensor.labelingsAt marked cs) :
    degreeAt marked l = (l.map (fun p => labelWeight p.2)).sum + 1 := by
  obtain ⟨projection,fix⟩ := (mem_labelingsAt_iff _ _ _).mp valid
  induction l generalizing cs with
  | nil => simp_all
  | cons p l ih =>
    have hp := fix p List.mem_cons_self
    have markedTail : ∀ q ∈ l, q.1 = marked → q.2 = true := fun q h => fix q (List.mem_cons_of_mem _ h)
    subst cs
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.map_cons] at inCs
    have headDegree : degreeAt marked (p :: l) = (if p.1 = marked then 0 else labelWeight p.2) + degreeAt marked l := rfl
    rw [headDegree, List.map_cons, List.sum_cons]
    by_cases same : p.1 = marked
    · have hTail : degreeAt marked l = (l.map fun q => labelWeight q.2).sum := by
        unfold degreeAt
        congr 1
        apply List.map_congr_left
        intro q hq
        have ne : q.1 ≠ marked := fun eq => nd.1 (same.symm ▸ eq ▸ List.mem_map_of_mem hq)
        simp [ne]
      simp [same, hp same, labelWeight, hTail]
      omega
    · have tailIn := (List.mem_cons.mp inCs).resolve_left (Ne.symm same)
      rw [ih _ nd.2 tailIn ((mem_labelingsAt_iff _ _ _).mpr ⟨rfl,markedTail⟩) rfl markedTail]
      simp [same, Int.add_assoc]

open ResolutionLabelDegree (totalWeight)

theorem quantumDegreeAt_totalWeight (x : Grid w) (s : State w) :
    quantumDegreeAt x s = quantumShift w s.height +
      (totalWeight (closedComponents (rows w s.bits)) (vertexColor (relabeled x s)) + 1) := by
  have valid := relabeled_valid x s
  have projection : (relabeled x s).map Prod.fst = closedComponents (rows w s.bits) :=
    ((mem_labelingsAt_iff _ _ _).mp valid).1
  rw [quantumDegreeAt, at_weight _ _ (closedComponents_nodup _) (circle_mem _ _) valid]
  congr 2
  unfold totalWeight
  rw [← projection, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hc : p.1 ∈ closedComponents (rows w s.bits) := projection ▸ List.mem_map_of_mem hp
  have head : p.1.headD (0,0) ∈ p.1 := ResolutionLabelDegree.block_head_mem (closedComponents_nonempty hc)
  rw [Function.comp_apply, ResolutionLabelDegree.blockWeight,
    vertexColor_of_circle_of_projection _ projection hp head]
  rfl

/-- A tensor basis coefficient is determined by the two grid colorings. -/
theorem coefficient_grid_iff (rows : ResolvedRows n) {s t : Labeling}
    (hs : s.map Prod.fst = closedComponents rows) (ht : t.map Prod.fst = closedComponents rows) :
    BarNatanBasisChange.coefficient s t = true ↔ ∀ x ∈ closedVertices n rows.length,
      BarNatanLocalAlgebra.changeBasis (vertexColor s x) (vertexColor t x) = true := by
  let cs := closedComponents rows
  have compare : BarNatanBasisChange.coefficient s t =
      cs.all (fun c => BarNatanLocalAlgebra.changeBasis (vertexColor s (c.headD mark)) (vertexColor t (c.headD mark))) :=
    (congr (congrArg BarNatanBasisChange.coefficient (readColor_vertexColor_of_projection rows hs))
      (readColor_vertexColor_of_projection rows ht)).symm.trans (BarNatanEdgeTensor.coefficient_readColor _ _ _)
  rw [compare, List.all_eq_true]
  have head (c : List Vertex) (hc : c ∈ cs) : c.headD mark ∈ c :=
    ResolutionLabelDegree.block_head_mem (closedComponents_nonempty hc)
  have grid (c : List Vertex) (hc : c ∈ cs) : c.headD mark ∈ closedVertices n rows.length :=
    (closedComponents_flatten_perm rows).mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,head c hc⟩)
  refine ⟨fun h x hx => ?_,fun h c hc => h _ (grid c hc)⟩
  obtain ⟨c,hc,hm,_⟩ := closedComponents_unique_block rows hx
  obtain ⟨p,hp,pCircle⟩ := List.mem_map.mp (hs.symm ▸ hc)
  obtain ⟨q,hq,qCircle⟩ := List.mem_map.mp (ht.symm ▸ hc)
  have sColor := (vertexColor_of_circle_of_projection rows hs hp (pCircle.symm ▸ hm)).trans
    (vertexColor_of_circle_of_projection rows hs hp (pCircle.symm ▸ head c hc)).symm
  have tColor := (vertexColor_of_circle_of_projection rows ht hq (qCircle.symm ▸ hm)).trans
    (vertexColor_of_circle_of_projection rows ht hq (qCircle.symm ▸ head c hc)).symm
  rw [sColor, tColor, pCircle, qCircle]
  exact h c hc

end

end Jones.Khovanov.BarNatanBasepointCube
