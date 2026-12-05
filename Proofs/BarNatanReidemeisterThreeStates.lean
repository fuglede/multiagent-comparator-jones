import Proofs.BarNatanReidemeisterThreeCodes
import Proofs.BarNatanBasepointGeometry
import Proofs.SmoothingBlockColors

/-! Transport enhanced states between sectors with the same boundary matching. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open Classical ComponentGraph ConcreteCube ChainBasis ResolutionComponents SmoothingBlockReduction
open CutPermutation (Coloring)
open BarNatanBasepointCube
open ReidemeisterThreeSmoothing (Side Sector Shape shape circles wideDiagram reduction)
open ResolutionLabelDegree (totalWeight)
open BarNatanLocalAlgebra (changeBasis)
open BarNatanBasisChange (coefficient)

variable {n : Nat} {i j : Fin n} {w : BraidWord n}

/-- The enhanced states in one sector of the three-crossing cube. -/
abbrev SectorState (i j : Fin n) (side : Side) (w : BraidWord n) (s : Sector) :=
  {u : State (word i j side w) // sectorOf u.bits = s}

private abbrev block (i j : Fin n) (side : Side) (s : Sector) :=
  ReidemeisterThreeSmoothing.rows i j side s

private theorem grid_length (side : Side) (s : Sector) (c : Fin w.length → Bool) :
    (block i j side s).length + (rows w c).length = (word i j side w).length := by
  simp only [block, ReidemeisterThreeSmoothing.rows_length, rows, List.length_map, orientedRows_length]
  change 3+w.length = w.length+3
  omega

namespace SectorState

variable {side other : Side} {s t : Sector}

/-- Keep the suffix bits of the state. -/
def suffixBits (u : SectorState i j side w s) : Fin w.length → Bool := tailBits u.val.bits

theorem rebuild (u : SectorState i j side w s) : withPrefix s u.suffixBits = u.val.bits := by
  exact (congrArg (fun sector => withPrefix sector u.suffixBits) u.property).symm.trans
    (prefix_sectorOf _)

theorem colored (u : SectorState i j side w s) :
    Coloring (closedEdges (block i j side s ++ rows w u.suffixBits)) u.val.color := by
  have valid := u.val.colored
  rwa [← u.rebuild, rows_prefix] at valid

private theorem state_color {w : BraidWord n} {code : Fin w.length → Bool} {c : Vertex → Bool}
    (valid : Coloring (closedEdges (rows w code)) c) (marked : c mark = true) {x : Vertex}
    (hx : x ∈ closedVertices n w.length) : (stateOfColor code c valid).color x = c x := by
  have h := stateOfColor_relabeled (original w) ⟨x,hx⟩ code c valid marked
  rw [relabeled_original] at h
  exact h

variable (adjacent : i.val+1 = j.val)

/-- An identification of the ordinary components in two local sectors. -/
structure OrdinaryMatch (side : Side) (s : Sector) (other : Side) (t : Sector) where
  same : shape side s = shape other t
  source : circles s = 0
  target : circles t = 0

theorem OrdinaryMatch.reverse (m : OrdinaryMatch side s other t) : OrdinaryMatch other t side s :=
  ⟨m.same.symm, m.target, m.source⟩

private noncomputable def sourceReduction (m : OrdinaryMatch side s other t) :
    Reduction (block i j side s) (wideDiagram i (shape side s)) 0 :=
  m.source ▸ reduction i j adjacent side s

private noncomputable def targetReduction (m : OrdinaryMatch side s other t) :
    Reduction (block i j other t) (wideDiagram i (shape side s)) 0 :=
  (congrArg (wideDiagram i) m.same.symm) ▸ (m.target ▸ reduction i j adjacent other t : Reduction (block i j other t)
    (wideDiagram i (shape other t)) 0)

private noncomputable def moveColor (m : OrdinaryMatch side s other t)
    (u : SectorState i j side w s) : Vertex → Bool :=
  (targetReduction adjacent m).copyColor (block i j side s) u.val.color

private theorem moveColor_colored (m : OrdinaryMatch side s other t) (u : SectorState i j side w s) :
    Coloring (closedEdges (rows (word i j other w) (withPrefix t u.suffixBits))) (moveColor adjacent m u) := by
  rw [rows_prefix]
  exact (sourceReduction adjacent m).copyColor_colored (targetReduction adjacent m) _ u.colored

/-- Move a state to a sector with the same resolved connections and no extra circle. -/
noncomputable def move (m : OrdinaryMatch side s other t) (u : SectorState i j side w s) :
    SectorState i j other w t :=
  ⟨stateOfColor (withPrefix t u.suffixBits) (moveColor adjacent m u) (moveColor_colored adjacent m u),
    sectorOf_prefix _ _⟩

@[simp] theorem move_suffixBits (m : OrdinaryMatch side s other t) (u : SectorState i j side w s) :
    (move adjacent m u).suffixBits = u.suffixBits := tailBits_prefix _ _

private theorem move_color (m : OrdinaryMatch side s other t) (u : SectorState i j side w s)
    {x : Vertex} (hx : x ∈ closedVertices n (word i j other w).length) :
    (move adjacent m u).val.color x = moveColor adjacent m u x := by
  apply state_color (moveColor_colored adjacent m u) _ hx
  rw [show mark = (0,0) from rfl, moveColor, Reduction.copyColor_top _ _ _ (Nat.zero_le n)]
  exact u.val.marked

theorem move_exterior (m : OrdinaryMatch side s other t) (u : SectorState i j side w s)
    {x : Vertex} (hx : x ∈ closedVertices n (word i j other w).length)
    (exterior : x.1 = 0 ∨ 3 ≤ x.1) : (move adjacent m u).val.color x = u.val.color x := by
  rw [move_color adjacent m u hx, moveColor]
  rcases x with ⟨r,c⟩
  have col := (mem_closedVertices.mp hx).2
  rcases exterior with hr | hr
  · change r = 0 at hr
    subst r
    exact Reduction.copyColor_top _ _ _ col
  · have eq : r = (block i j other t).length + (r-3) := by
      simp only [block, ReidemeisterThreeSmoothing.rows_length]
      omega
    conv => lhs; rw [eq]
    rw [Reduction.copyColor_tail _ _ _ _ col]
    exact congrArg (fun y => u.val.color (y,c)) (by simp [block]; omega)

private theorem extended_cast_diagram {rows : Rows n} {left right : List Edge} {c : Nat}
    (eq : left = right) (r : Reduction rows left c) (x : Vertex) :
    (eq ▸ r : Reduction rows right c).extended x = r.extended x := by
  subst right
  rfl

private theorem copy_roundtrip (m : OrdinaryMatch side s other t) (u : SectorState i j side w s)
    {x : Vertex} (hx : x ∈ closedVertices n (word i j side w).length) :
    moveColor adjacent m.reverse (move adjacent m u) x = u.val.color x := by
  have sameProjection :
      (targetReduction adjacent m.reverse).extended x = (sourceReduction adjacent m).extended x := by
    exact extended_cast_diagram (congrArg (wideDiagram i) m.same) (sourceReduction adjacent m) x
  change (targetReduction adjacent m.reverse).copyColor _ (move adjacent m u).val.color x = _
  unfold Reduction.copyColor
  rw [sameProjection]
  exact (sourceReduction adjacent m).copyColor_roundtrip (targetReduction adjacent m) _ u.colored
    (fun z hz => move_color adjacent m u (grid_length other t u.suffixBits ▸ hz))
    (Eq.symm (grid_length side s u.suffixBits) ▸ hx)

@[simp] theorem move_reverse (m : OrdinaryMatch side s other t) (u : SectorState i j side w s) :
    move adjacent m.reverse (move adjacent m u) = u := by
  apply Subtype.ext
  apply State.ext_by_bits_color
  · rw [← (move adjacent m.reverse (move adjacent m u)).rebuild, move_suffixBits, move_suffixBits, u.rebuild]
  · funext x
    by_cases hx : x ∈ closedVertices n (word i j side w).length
    · rw [move_color adjacent m.reverse _ hx, copy_roundtrip adjacent m u hx]
    · rw [State.padding _ _ hx, State.padding _ _ hx]

include adjacent in
/-- The suffix code and exterior colors determine a state in a circle-free sector. -/
theorem ext_exterior (noCircle : circles s = 0) {u v : SectorState i j side w s}
    (tail : u.suffixBits = v.suffixBits)
    (agree : ∀ x ∈ closedVertices n (word i j side w).length,
      x.1 = 0 ∨ 3 ≤ x.1 → u.val.color x = v.val.color x) : u = v := by
  apply Subtype.ext
  apply State.ext_by_bits_color (by rw [← u.rebuild, ← v.rebuild, tail])
  funext x
  by_cases hx : x ∈ closedVertices n (word i j side w).length
  · have red : Reduction (block i j side s) (wideDiagram i (shape side s)) 0 :=
      noCircle ▸ reduction i j adjacent side s
    have vColored := v.colored
    rw [← tail] at vColored
    apply red.eq_on_grid_of_exterior _ u.colored vColored _ ((grid_length side s u.suffixBits).symm ▸ hx)
    intro z hz exterior
    apply agree z (grid_length side s u.suffixBits ▸ hz)
    simpa [block] using exterior
  · rw [u.val.padding x hx, v.val.padding x hx]

/-- The state transport preserves the total weight of the component labels. -/
theorem move_weight (m : OrdinaryMatch side s other t) (u : SectorState i j side w s) :
    totalWeight (closedComponents (rows (word i j other w) (move adjacent m u).val.bits))
      (move adjacent m u).val.color = totalWeight (closedComponents (rows (word i j side w) u.val.bits)) u.val.color := by
  rw [← u.rebuild, ← (move adjacent m u).rebuild, move_suffixBits, rows_prefix, rows_prefix]
  symm
  exact (sourceReduction adjacent m).totalWeight_copyColor (targetReduction adjacent m) _ u.colored
    (fun z hz => move_color adjacent m u (grid_length other t u.suffixBits ▸ hz))

private theorem height_sector (u : SectorState i j side w s) :
    u.val.height = codeHeight u.suffixBits + localHeight s := by
  rw [State.height, ← u.rebuild, height_prefix]

/-- Matched sectors have the same quantum degree after the local height shift. -/
theorem move_quantum (m : OrdinaryMatch side s other t) (u : SectorState i j side w s) :
    (move adjacent m u).val.bidegree.2 - (localHeight t : Int) =
      u.val.bidegree.2 - (localHeight s : Int) := by
  rw [← quantumDegreeAt_original (move adjacent m u).val, ← quantumDegreeAt_original u.val,
    quantumDegreeAt_totalWeight, quantumDegreeAt_totalWeight, relabeled_original, relabeled_original,
    height_sector, height_sector, move_suffixBits, quantumShift_prefix, quantumShift_prefix]
  have weight := move_weight adjacent m u
  change _ + (totalWeight _ (move adjacent m u).val.color + 1) - _ =
    _ + (totalWeight _ u.val.color + 1) - _
  rw [weight]
  omega

/-- The oriented state belongs to the all-zero local sector. -/
def canonicalSector (side : Side) : SectorState i j side w .none :=
  ⟨BarNatanColoring.canonical (word i j side w), by rw [canonical_bits, sectorOf_prefix]⟩

/-- Changing the all-zero local resolution carries the canonical coloring. -/
theorem move_canonical (m : OrdinaryMatch side .none other .none) :
    move adjacent m (canonicalSector (i := i) (j := j) (w := w) side) = canonicalSector other := by
  have sameSuffix : (canonicalSector (i := i) (j := j) (w := w) side).suffixBits =
      (canonicalSector (i := i) (j := j) (w := w) other).suffixBits := by
    change tailBits (BarNatanColoring.canonical (word i j side w)).bits =
      tailBits (BarNatanColoring.canonical (word i j other w)).bits
    simp only [canonical_bits, tailBits_prefix]
  have sameColor : (canonicalSector (i := i) (j := j) (w := w) side).val.color =
      (canonicalSector (i := i) (j := j) (w := w) other).val.color := by
    change (BarNatanColoring.canonical (word i j side w)).color =
      (BarNatanColoring.canonical (word i j other w)).color
    rw [BarNatanColoring.canonical_color, BarNatanColoring.canonical_color]
    rfl
  apply Subtype.ext
  apply State.ext_by_bits_color
  · rw [← (move adjacent m (canonicalSector side)).rebuild, move_suffixBits, sameSuffix,
      (canonicalSector other).rebuild]
  · funext x
    by_cases hx : x ∈ closedVertices n (word i j other w).length
    · rw [move_color adjacent m _ hx, moveColor, sameColor]
      exact (targetReduction adjacent m).copyColor_self _ (by simp [block])
        (canonicalSector other).colored ((grid_length other .none (canonicalSector other).suffixBits).symm ▸ hx)
    · rw [State.padding _ _ hx, State.padding _ _ hx]

private theorem coefficient_iff {side : Side} {s : Sector} {u v : SectorState i j side w s}
    (tail : u.suffixBits = v.suffixBits) :
    coefficient u.val.labels v.val.labels = true ↔
      ∀ x ∈ closedVertices n (word i j side w).length, changeBasis (u.val.color x) (v.val.color x) = true := by
  have sameCode : u.val.bits = v.val.bits := by rw [← u.rebuild, ← v.rebuild, tail]
  have uValid := ((mem_labelings_iff _ _).mp u.val.valid).1
  have vValid := sameCode.symm ▸ ((mem_labelings_iff _ _).mp v.val.valid).1
  simpa only [State.color, rows, List.length_map, orientedRows_length] using coefficient_grid_iff _ uValid vValid

/-- The state transport preserves each coefficient of the tensor basis change. -/
theorem move_coefficient (m : OrdinaryMatch side s other t) {u v : SectorState i j side w s}
    (tail : u.suffixBits = v.suffixBits) :
    coefficient (move adjacent m u).val.labels (move adjacent m v).val.labels =
      coefficient u.val.labels v.val.labels := by
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_iff (by simpa only [move_suffixBits] using tail), coefficient_iff tail]
  have vColored := v.colored
  rw [← tail] at vColored
  simpa only [grid_length] using ((sourceReduction adjacent m).copyColor_relation (targetReduction adjacent m) _ u.colored vColored
    (fun z hz => move_color adjacent m u (grid_length other t u.suffixBits ▸ hz))
    (fun z hz => move_color adjacent m v (grid_length other t u.suffixBits ▸ hz))
    (fun a b => changeBasis a b = true)).symm

variable (side : Side)

private theorem outer_shape : shape side .outer = shape side .first := by cases side <;> rfl

private noncomputable def firstReduction :
    Reduction (block i j side .first) (wideDiagram i (shape side .first)) 0 :=
  reduction i j adjacent side .first

private noncomputable def outerReduction :
    Reduction (block i j side .outer) (wideDiagram i (shape side .first)) 1 :=
  (congrArg (wideDiagram i) (outer_shape side)) ▸ reduction i j adjacent side .outer

private abbrev circlePoint : Vertex :=
  ReidemeisterThreeSmoothing.placeVertex i (ReidemeisterThreeSmoothing.circleVertex side)

/-- The label of the independent circle in a state of the outer sector. -/
def circleLabel (u : SectorState i j side w .outer) : Bool := u.val.color (circlePoint (i := i) side)

include adjacent in
private theorem circlePoint_mem : circlePoint (i := i) side ∈ closedVertices n (word i j side w).length := by
  apply mem_closedVertices.mpr
  have bound := (mem_closedVertices.mp (ReidemeisterThreeSmoothing.circleVertex_mem side)).2
  have jBound := j.isLt
  refine ⟨?_,?_⟩
  · change 1 ≤ w.length+3
    omega
  · change i.val + (ReidemeisterThreeSmoothing.circleVertex side).2 ≤ n
    omega

private theorem extended_circle :
    (outerReduction (i := i) (j := j) adjacent side).extended (circlePoint (i := i) side) = (0,n+1) :=
  (extended_cast_diagram (congrArg (wideDiagram i) (outer_shape side)) _ _).trans
    (ReidemeisterThreeSmoothing.wide_circle_projects i j adjacent side)

private noncomputable def withCircleColor (u : SectorState i j side w .first) (label : Bool) : Vertex → Bool :=
  (outerReduction adjacent side).copyWithCircle (block i j side .first) u.val.color label

private noncomputable def withoutCircleColor (u : SectorState i j side w .outer) : Vertex → Bool :=
  (firstReduction adjacent side).copyColor (block i j side .outer) u.val.color

private theorem withCircle_colored (u : SectorState i j side w .first) (label : Bool) :
    Coloring (closedEdges (rows (word i j side w) (withPrefix .outer u.suffixBits)))
      (withCircleColor adjacent side u label) := by
  rw [rows_prefix]
  exact (firstReduction adjacent side).copyWithCircle_colored (outerReduction adjacent side)
    _ u.colored label

private theorem withoutCircle_colored (u : SectorState i j side w .outer) :
    Coloring (closedEdges (rows (word i j side w) (withPrefix .first u.suffixBits)))
      (withoutCircleColor adjacent side u) := by
  rw [rows_prefix]
  exact (outerReduction adjacent side).copyColor_colored (firstReduction adjacent side) _ u.colored

/-- Add a chosen circle label and switch to the outer sector. -/
noncomputable def withCircle (u : SectorState i j side w .first) (label : Bool) :
    SectorState i j side w .outer :=
  ⟨stateOfColor (withPrefix .outer u.suffixBits) (withCircleColor adjacent side u label)
    (withCircle_colored adjacent side u label), sectorOf_prefix _ _⟩

/-- Retain the ordinary components of a state in the outer sector. -/
noncomputable def withoutCircle (u : SectorState i j side w .outer) : SectorState i j side w .first :=
  ⟨stateOfColor (withPrefix .first u.suffixBits) (withoutCircleColor adjacent side u)
    (withoutCircle_colored adjacent side u), sectorOf_prefix _ _⟩

@[simp] theorem withCircle_suffixBits (u : SectorState i j side w .first) (label : Bool) :
    (withCircle adjacent side u label).suffixBits = u.suffixBits := tailBits_prefix _ _

@[simp] theorem withoutCircle_suffixBits (u : SectorState i j side w .outer) :
    (withoutCircle adjacent side u).suffixBits = u.suffixBits := tailBits_prefix _ _

private theorem withCircle_color (u : SectorState i j side w .first) (label : Bool)
    {x : Vertex} (hx : x ∈ closedVertices n (word i j side w).length) :
    (withCircle adjacent side u label).val.color x = withCircleColor adjacent side u label x := by
  apply state_color (withCircle_colored adjacent side u label) _ hx
  rw [show mark = (0,0) from rfl, withCircleColor, Reduction.copyWithCircle_top _ _ _ _ (Nat.zero_le n)]
  exact u.val.marked

private theorem withoutCircle_color (u : SectorState i j side w .outer)
    {x : Vertex} (hx : x ∈ closedVertices n (word i j side w).length) :
    (withoutCircle adjacent side u).val.color x = withoutCircleColor adjacent side u x := by
  apply state_color (withoutCircle_colored adjacent side u) _ hx
  rw [show mark = (0,0) from rfl, withoutCircleColor, Reduction.copyColor_top _ _ _ (Nat.zero_le n)]
  exact u.val.marked

theorem withCircle_exterior (u : SectorState i j side w .first) (label : Bool)
    {x : Vertex} (hx : x ∈ closedVertices n (word i j side w).length)
    (exterior : x.1 = 0 ∨ 3 ≤ x.1) :
    (withCircle adjacent side u label).val.color x = u.val.color x := by
  rw [withCircle_color adjacent side u label hx, withCircleColor]
  rcases x with ⟨r,c⟩
  have col := (mem_closedVertices.mp hx).2
  rcases exterior with hr | hr
  · change r = 0 at hr
    subst r
    exact Reduction.copyWithCircle_top _ _ _ _ col
  · have eq : r = (block i j side .outer).length + (r-3) := by
      simp only [block, ReidemeisterThreeSmoothing.rows_length]
      omega
    conv => lhs; rw [eq]
    rw [Reduction.copyWithCircle_tail _ _ _ _ _ col]
    exact congrArg (fun y => u.val.color (y,c)) (by simp [block]; omega)

@[simp] theorem withCircle_label (u : SectorState i j side w .first) (label : Bool) :
    circleLabel side (withCircle adjacent side u label) = label := by
  rw [circleLabel, withCircle_color adjacent side u label (circlePoint_mem adjacent side)]
  exact (outerReduction adjacent side).copyWithCircle_at_marker _ _ (extended_circle adjacent side)

@[simp] theorem without_withCircle (u : SectorState i j side w .first) (label : Bool) :
    withoutCircle adjacent side (withCircle adjacent side u label) = u := by
  apply Subtype.ext
  apply State.ext_by_bits_color
  · rw [← (withoutCircle adjacent side (withCircle adjacent side u label)).rebuild,
      withoutCircle_suffixBits, withCircle_suffixBits, u.rebuild]
  · funext x
    by_cases hx : x ∈ closedVertices n (word i j side w).length
    · rw [withoutCircle_color adjacent side _ hx]
      exact (firstReduction adjacent side).forget_copiedCircle (outerReduction adjacent side) _
        u.colored label (fun z hz => withCircle_color adjacent side u label
          (grid_length side .outer u.suffixBits ▸ hz)) ((grid_length side .first u.suffixBits).symm ▸ hx)
    · rw [State.padding _ _ hx, State.padding _ _ hx]

@[simp] theorem with_withoutCircle (u : SectorState i j side w .outer) :
    withCircle adjacent side (withoutCircle adjacent side u) (circleLabel side u) = u := by
  apply Subtype.ext
  apply State.ext_by_bits_color
  · rw [← (withCircle adjacent side (withoutCircle adjacent side u) (circleLabel side u)).rebuild,
      withCircle_suffixBits, withoutCircle_suffixBits, u.rebuild]
  · funext x
    by_cases hx : x ∈ closedVertices n (word i j side w).length
    · rw [withCircle_color adjacent side _ _ hx]
      exact (firstReduction adjacent side).recover_copiedCircle (outerReduction adjacent side) _
        u.colored (fun z hz => withoutCircle_color adjacent side u
          (grid_length side .first u.suffixBits ▸ hz))
        ((grid_length side .outer u.suffixBits).symm ▸ circlePoint_mem adjacent side)
        (extended_circle adjacent side) ((grid_length side .outer u.suffixBits).symm ▸ hx)
    · rw [State.padding _ _ hx, State.padding _ _ hx]

/-- Adding the interior circle adds the weight of the chosen label. -/
theorem withCircle_weight (u : SectorState i j side w .first) (label : Bool) :
    totalWeight (closedComponents (rows (word i j side w) (withCircle adjacent side u label).val.bits))
      (withCircle adjacent side u label).val.color =
      totalWeight (closedComponents (rows (word i j side w) u.val.bits)) u.val.color +
        ResolutionLabelDegree.labelWeight label := by
  rw [← u.rebuild, ← (withCircle adjacent side u label).rebuild, withCircle_suffixBits, rows_prefix, rows_prefix]
  exact (firstReduction adjacent side).totalWeight_copyWithCircle (outerReduction adjacent side) _
    u.colored label (fun z hz => withCircle_color adjacent side u label (grid_length side .outer u.suffixBits ▸ hz))

/-- Inserting the circle preserves the quantum degree for X and raises it
by two for the label 1. -/
theorem withCircle_quantum (u : SectorState i j side w .first) (label : Bool) :
    (withCircle adjacent side u label).val.bidegree.2 = u.val.bidegree.2 + (if label then 0 else 2) := by
  rw [← quantumDegreeAt_original (withCircle adjacent side u label).val, ← quantumDegreeAt_original u.val,
    quantumDegreeAt_totalWeight, quantumDegreeAt_totalWeight, relabeled_original, relabeled_original,
    height_sector, height_sector, withCircle_suffixBits, quantumShift_prefix, quantumShift_prefix]
  have weight := withCircle_weight adjacent side u label
  change _ + (totalWeight _ (withCircle adjacent side u label).val.color + 1) =
    _ + (totalWeight _ u.val.color + 1) + _
  rw [weight]
  cases label <;> simp [localHeight, ResolutionLabelDegree.labelWeight] <;> omega

/-- Adding the interior circle multiplies the tensor coefficient by the
basis-change factor for that label. -/
theorem withCircle_coefficient {u v : SectorState i j side w .first} (tail : u.suffixBits = v.suffixBits)
    (a b : Bool) :
    coefficient (withCircle adjacent side u a).val.labels (withCircle adjacent side v b).val.labels =
      (coefficient u.val.labels v.val.labels && changeBasis a b) := by
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_iff (by simpa only [withCircle_suffixBits] using tail), Bool.and_eq_true,
    coefficient_iff tail]
  have vColored := v.colored
  rw [← tail] at vColored
  simpa only [grid_length] using (firstReduction adjacent side).copyWithCircle_relation (outerReduction adjacent side) _
    u.colored vColored a b
    (fun z hz => withCircle_color adjacent side u a (grid_length side .outer u.suffixBits ▸ hz))
    (fun z hz => withCircle_color adjacent side v b (grid_length side .outer u.suffixBits ▸ hz))
    (fun a b => changeBasis a b = true)

end SectorState

end Jones.Khovanov.BarNatanReidemeisterThree
