import Proofs.BarNatanReidemeisterTwoCircle
import Proofs.SmoothingIdentityDiagram

/-! Enhanced states in the two-through-smoothing sector. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents SmoothingBlockReduction
open CutPermutation (Coloring)
open BarNatanBasepointCube
open ReidemeisterTwoSmoothing (block)

noncomputable section

variable {n : Nat}

private def trim (v : Vertex) : Vertex := lowerRow (lowerRow v)
private def lift (v : Vertex) : Vertex := (v.1+2,v.2)

private theorem trim_mem {r : Nat} {v : Vertex} (hv : v ∈ closedVertices n (r+2)) : trim v ∈ closedVertices n r :=
  lowerRow_mem (lowerRow_mem hv)

private theorem lift_mem {r : Nat} {v : Vertex} (hv : v ∈ closedVertices n r) : lift v ∈ closedVertices n (r+2) := by
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  exact mem_closedVertices.mpr ⟨Nat.add_le_add_right hr 2,hc⟩

@[simp] private theorem trim_lift (v : Vertex) : trim (lift v) = v := by
  rcases v with ⟨r,c⟩
  simp [trim, lift, lowerRow]

private theorem trim_connected_iff (i : Fin n) (tail : Rows n) {x y : Vertex}
    (hx : x ∈ closedVertices n (tail.length+2)) (hy : y ∈ closedVertices n (tail.length+2)) :
    Connected (closedEdges (block i .vertical .vertical ++ tail)) x y ↔
      Connected (closedEdges tail) (trim x) (trim y) :=
  (lowerRow_connected_iff i ((i,.vertical)::tail) hx hy).trans
    (lowerRow_connected_iff i tail (lowerRow_mem hx) (lowerRow_mem hy))

private theorem trimColor_colored (i : Fin n) (tail : Rows n) {color : Vertex → Bool}
    (valid : Coloring (closedEdges tail) color) : Coloring (closedEdges (block i .vertical .vertical ++ tail)) (color ∘ trim) := by
  intro x y path
  apply valid (path.map trim _ _ ?_)
  intro e he
  have ⟨hx,hy⟩ := closedEdges_endpoints he
  exact (trim_connected_iff i tail hx hy).mp (.edge he)

private theorem liftColor_colored (i : Fin n) (tail : Rows n) {color : Vertex → Bool}
    (valid : Coloring (closedEdges (block i .vertical .vertical ++ tail)) color) : Coloring (closedEdges tail) (color ∘ lift) := by
  intro x y path
  apply valid (path.map lift _ _ ?_)
  intro e he
  have ⟨hx,hy⟩ := closedEdges_endpoints he
  apply (trim_connected_iff i tail (lift_mem hx) (lift_mem hy)).mpr
  simpa only [trim_lift] using (Connected.edge he)

variable (i : Fin n) (sign : Sign) (w : BraidWord n)

/-- The state lies in the oriented two-through-smoothing sector. -/
def Through (s : PairState i sign w) : Prop := s.bits = verticalBits sign (tailBits s.bits)

private theorem through_colored (s : PairState i sign w) (hv : Through i sign w s) :
    Coloring (closedEdges (block i .vertical .vertical ++ rows w (tailBits s.bits))) s.color := by
  have h := s.colored
  rw [show s.bits = verticalBits sign (tailBits s.bits) from hv, rows_vertical] at h
  exact h

private theorem through_pushColor (s : State w) :
    Coloring (closedEdges (rows (pairWord i sign w) (verticalBits sign s.bits))) (s.color ∘ trim) := by
  rw [rows_vertical]
  exact trimColor_colored i _ s.colored

private theorem through_pullColor (s : PairState i sign w) (hv : Through i sign w s) :
    Coloring (closedEdges (rows w (tailBits s.bits))) (s.color ∘ lift) :=
  liftColor_colored i _ (through_colored i sign w s hv)

/-- Insert the two vertical smoothings into an enhanced state. -/
def throughState (s : State w) : PairState i sign w :=
  stateOfColor (verticalBits sign s.bits) (s.color ∘ trim) (through_pushColor i sign w s)

def forgetThrough (s : PairState i sign w) (hv : Through i sign w s) : State w :=
  stateOfColor (tailBits s.bits) (s.color ∘ lift) (through_pullColor i sign w s hv)

@[simp] theorem throughState_bits (s : State w) : (throughState i sign w s).bits = verticalBits sign s.bits := rfl

@[simp] theorem forgetThrough_bits (s : PairState i sign w) (hv : Through i sign w s) :
    (forgetThrough i sign w s hv).bits = tailBits s.bits := rfl

@[simp] theorem throughState_through (s : State w) : Through i sign w (throughState i sign w s) := by simp [Through]

theorem throughState_color (s : State w) {x : Vertex} (hx : x ∈ closedVertices n (pairWord i sign w).length) :
    (throughState i sign w s).color x = s.color (trim x) := by
  have mk : (s.color ∘ trim) mark = true := s.marked
  have target := stateOfColor_relabeled (original (pairWord i sign w)) ⟨x,hx⟩ (verticalBits sign s.bits) (s.color ∘ trim)
    (through_pushColor i sign w s) mk
  rw [relabeled_original] at target
  exact target

private theorem original_wrap (s : PairState i sign w) (hv : Through i sign w s) {x : Vertex}
    (hx : x ∈ closedVertices n (pairWord i sign w).length) : s.color (lift (trim x)) = s.color x := by
  have xg : x ∈ closedVertices n ((rows w (tailBits s.bits)).length+2) := by simpa [rows] using hx
  have yg := lift_mem (trim_mem xg)
  apply through_colored i sign w s hv ((trim_connected_iff i (rows w (tailBits s.bits)) yg xg).mpr ?_)
  rw [trim_lift]
  exact .refl _

theorem forgetThrough_color (s : PairState i sign w) (hv : Through i sign w s) {x : Vertex}
    (hx : x ∈ closedVertices n w.length) : (forgetThrough i sign w s hv).color x = s.color (lift x) := by
  have markGrid : mark ∈ closedVertices n (pairWord i sign w).length := by simp [mark,mem_closedVertices]
  have markX : (s.color ∘ lift) mark = true := (original_wrap i sign w s hv markGrid).trans s.marked
  have target := stateOfColor_relabeled (original w) ⟨x,hx⟩ (tailBits s.bits) (s.color ∘ lift)
    (through_pullColor i sign w s hv) markX
  rw [relabeled_original] at target
  exact target

theorem forgetThrough_rowColor (s : PairState i sign w) (hv : Through i sign w s) (r c : Nat)
    (hr : r ≤ w.length) (hc : c ≤ n) : (forgetThrough i sign w s hv).color (r,c) = s.color (r+2,c) :=
  forgetThrough_color i sign w s hv (mem_closedVertices.mpr ⟨hr,hc⟩)

@[simp] theorem forget_throughState (s : State w) :
    forgetThrough i sign w (throughState i sign w s) (throughState_through i sign w s) = s := by
  apply State.ext_by_bits_color (by simp)
  funext x
  by_cases hx : x ∈ closedVertices n w.length
  · rw [forgetThrough_color i sign w _ _ hx,
      throughState_color i sign w s (show lift x ∈ closedVertices n (pairWord i sign w).length from lift_mem hx), trim_lift]
  · rw [State.padding _ _ hx, s.padding _ hx]

@[simp] theorem through_forgetState (s : PairState i sign w) (hv : Through i sign w s) :
    throughState i sign w (forgetThrough i sign w s hv) = s := by
  apply State.ext_by_bits_color hv.symm
  funext x
  by_cases hx : x ∈ closedVertices n (pairWord i sign w).length
  · rw [throughState_color i sign w _ hx, forgetThrough_color i sign w s hv (trim_mem hx)]
    exact original_wrap i sign w s hv hx
  · rw [State.padding _ _ hx, s.padding _ hx]

private theorem oneVertical_weight (tail : Rows n) {u : Vertex → Bool} (colored : Coloring (closedEdges tail) u) :
    ResolutionLabelDegree.totalWeight (closedComponents ((i,.vertical) :: tail)) (u ∘ lowerRow) =
      ResolutionLabelDegree.totalWeight (closedComponents tail) u :=
  lowerRow_totalWeight i tail _ _ colored (fun _ _ => rfl)

private theorem oneVertical_color (tail : Rows n) {u : Vertex → Bool} (colored : Coloring (closedEdges tail) u) :
    Coloring (closedEdges ((i,.vertical)::tail)) (u ∘ lowerRow) := by
  intro x y path
  apply colored (path.map lowerRow _ _ ?_)
  intro e he
  obtain ⟨hx,hy⟩ := closedEdges_endpoints he
  exact (lowerRow_connected_iff i tail hx hy).mp (.edge he)

/-- The normalized quantum degree agrees with the braid with the inverse pair deleted. -/
theorem through_quantum (s : State w) : (throughState i sign w s).bidegree.2 = s.bidegree.2 := by
  rw [← quantumDegreeAt_original (throughState i sign w s), ← quantumDegreeAt_original s,
    quantumDegreeAt_totalWeight, quantumDegreeAt_totalWeight, relabeled_original, relabeled_original]
  have grade : (throughState i sign w s).height = s.height + 1 := height_vertical sign s.bits
  rw [grade, quantumShift_prefix, throughState_bits, rows_vertical]
  let tail := rows w s.bits
  have old := oneVertical_weight i tail s.colored
  have first := lowerRow_totalWeight i ((i,.vertical)::tail) (throughState i sign w s).color (s.color ∘ lowerRow)
    (oneVertical_color i tail s.colored) (fun _ hx => throughState_color i sign w s (by simpa [tail, rows] using hx))
  have exactWeight := first.trans old
  change quantumShift w s.height + (1:Int) - 1 +
    (ResolutionLabelDegree.totalWeight (closedComponents ((i,.vertical)::(i,.vertical)::tail)) (throughState i sign w s).color + 1) =
    quantumShift w s.height + (ResolutionLabelDegree.totalWeight (closedComponents tail) s.color + 1)
  rw [exactWeight]
  omega
open BarNatanLocalAlgebra (changeBasis)

/-- The two-through-smoothing sector has the original tensor coefficients. -/
theorem through_coefficient {s t : State w} (bits : s.bits = t.bits) :
    BarNatanBasisChange.coefficient (throughState i sign w s).labels (throughState i sign w t).labels =
      BarNatanBasisChange.coefficient s.labels t.labels := by
  have tAtS : t.labels.map Prod.fst = closedComponents (rows w s.bits) := bits.symm ▸ ((mem_labelings_iff _ _).mp t.valid).1
  have newBits : (throughState i sign w s).bits = (throughState i sign w t).bits := congrArg (verticalBits sign) bits
  have newT : (throughState i sign w t).labels.map Prod.fst =
      closedComponents (rows (pairWord i sign w) (throughState i sign w s).bits) :=
    newBits.symm ▸ ((mem_labelings_iff _ _).mp (throughState i sign w t).valid).1
  apply Bool.eq_iff_iff.mpr
  rw [coefficient_grid_iff _ ((mem_labelings_iff _ _).mp (throughState i sign w s).valid).1 newT,
    coefficient_grid_iff _ ((mem_labelings_iff _ _).mp s.valid).1 tAtS]
  constructor
  · intro test x hx
    have onGrid : x ∈ closedVertices n w.length := by simpa [rows] using hx
    have raised : lift x ∈ closedVertices n (pairWord i sign w).length := lift_mem onGrid
    have h := test (lift x) (by simpa [rows] using raised)
    change changeBasis ((throughState i sign w s).color (lift x)) ((throughState i sign w t).color (lift x)) = true at h
    rw [throughState_color i sign w s raised, throughState_color i sign w t raised, trim_lift] at h
    exact h
  · intro test x hx
    have onGrid : x ∈ closedVertices n (pairWord i sign w).length := by simpa [rows] using hx
    have down : trim x ∈ closedVertices n w.length := trim_mem onGrid
    change changeBasis ((throughState i sign w s).color x) ((throughState i sign w t).color x) = true
    rw [throughState_color i sign w s onGrid, throughState_color i sign w t onGrid]
    exact test (trim x) (by simpa [rows] using down)

@[simp] theorem through_canonical : throughState i sign w (BarNatanColoring.canonical w) =
    BarNatanColoring.canonical (pairWord i sign w) := by
  apply State.ext_by_bits_color (canonical_bits i sign w).symm
  funext x
  by_cases hx : x ∈ closedVertices n (pairWord i sign w).length
  · rw [throughState_color i sign w _ hx, BarNatanColoring.canonical_color, BarNatanColoring.canonical_color]
    have down : trim x ∈ closedVertices n w.length := trim_mem hx
    simp only [BarNatanColoring.canonicalColor, down, hx, ↓reduceIte]
    rfl
  · rw [State.padding _ _ hx, State.padding _ _ hx]

end

end Jones.Khovanov.BarNatanReidemeisterTwo
