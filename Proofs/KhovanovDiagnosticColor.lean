import Proofs.KhovanovDiagnosticMaskRules
import Proofs.KhovanovDiagnosticSaddleMatcher

/-! Interpretation of diagnostic bit masks as vertex colorings. -/

namespace Jones.Khovanov.Diagnostics

open ComponentGraph ResolutionComponents ResolutionLabelDegree CutPermutation

def maskColor (res : Resolution) (mask : Nat) (v : Vertex) : Bool :=
  ((res.circles.findIdx? (fun c => c.contains v)).map mask.testBit).getD false

def MaskFits (res : Resolution) (mask : Nat) : Prop :=
  ∀ k, res.circles.size ≤ k → mask.testBit k = false

theorem maskFits_iff_lt (res : Resolution) (mask : Nat) :
    MaskFits res mask ↔ mask < 2 ^ res.circles.size := by
  constructor
  · exact Nat.lt_pow_two_of_testBit mask
  · intro hm k hk
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk))

private theorem indexNodup {xs : Array (List Vertex)} (nd : xs.toList.Nodup) {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) (eq : xs[i] = xs[j]) : i = j := by
  have eq' : xs.toList[i]'(by simpa using hi) = xs.toList[j]'(by simpa using hj) := eq
  exact nd.getElem_inj.mp eq'

theorem maskColor_on_circle (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) (mask : Nat)
    {i : Nat} (hi : i < res.circles.size) {v : Vertex} (hv : v ∈ res.circles[i]!) :
    maskColor res mask v = mask.testBit i := by
  have perm := closedComponents_flatten_perm rows
  rw [← blocks] at perm
  have nd := perm.nodup_iff.mpr (closedVertices_nodup _ _)
  have noempty : ∀ c ∈ res.circles.toList, c ≠ [] :=
    fun c hc => closedComponents_nonempty (blocks ▸ hc)
  have ndBlocks := blocks_nodup_of_flatten _ nd noempty
  have inCircle : v ∈ res.circles[i] := by simpa only [getElem!_pos res.circles i hi] using hv
  have hFind : res.circles.findIdx? (fun c => c.contains v) = some i := by
    apply Array.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨hi,List.contains_iff_mem.mpr inCircle,?_⟩
    intro j hji hj
    have hjL : j < res.circles.size := Nat.lt_trans hji hi
    have same := component_eq_of_mem _ nd (Array.getElem_mem_toList hjL)
      (Array.getElem_mem_toList hi) (List.contains_iff_mem.mp hj) inCircle
    exact (Nat.ne_of_lt hji) (indexNodup ndBlocks hjL hi same)
  rw [maskColor, hFind]
  rfl

theorem circleIndex_of_vertex (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) {v : Vertex}
    (hv : v ∈ closedVertices n rows.length) :
    ∃ i, i < res.circles.size ∧ v ∈ res.circles[i]! := by
  have flat := closedComponents_flatten_perm rows
  rw [← blocks] at flat
  obtain ⟨c,hc,hvc⟩ := List.mem_flatten.mp (flat.mem_iff.mpr hv)
  obtain ⟨i,hi,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hc)
  exact ⟨i,hi,(getElem!_pos res.circles i hi).trans eq ▸ hvc⟩

theorem maskColor_outside (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) (mask : Nat) {v : Vertex}
    (hv : v ∉ closedVertices n rows.length) : maskColor res mask v = false := by
  have none : res.circles.findIdx? (fun c => c.contains v) = none := by
    apply Array.findIdx?_eq_none_iff.mpr
    intro c hc
    apply Bool.eq_false_iff.mpr
    intro h
    exact hv ((closedComponents_flatten_perm rows).mem_iff.mp
      (List.mem_flatten.mpr ⟨c,blocks ▸ Array.mem_toList_iff.mpr hc,List.contains_iff_mem.mp h⟩))
  rw [maskColor, none]
  rfl

theorem circle_eq_connected (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) {v w : Vertex} {i j : Nat}
    (hi : i < res.circles.size) (hj : j < res.circles.size)
    (hv : v ∈ res.circles[i]!) (hw : w ∈ res.circles[j]!) :
    Connected (closedEdges rows) v w ↔ i = j := by
  have hblock (k : Nat) (hk : k < res.circles.size) : res.circles[k]! ∈ res.circles.toList := by
    rw [getElem!_pos res.circles k hk]
    exact Array.getElem_mem_toList hk
  have f := closedComponents_flatten_perm rows
  rw [← blocks] at f
  have g : v ∈ closedVertices n rows.length := f.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,hblock i hi,hv⟩)
  have nd := f.nodup_iff.mpr (closedVertices_nodup _ _)
  have ndB := blocks_nodup_of_flatten _ nd
    (fun c hc => closedComponents_nonempty (blocks ▸ hc))
  constructor
  · intro c
    obtain ⟨d,hd,hvd,hwd⟩ := (closedComponents_connected rows g).mpr c
    have hd' : d ∈ res.circles.toList := blocks.symm ▸ hd
    have same := (component_eq_of_mem _ nd (hblock i hi) hd' hv hvd).trans
      (component_eq_of_mem _ nd hd' (hblock j hj) hwd hw)
    rw [getElem!_pos res.circles i hi, getElem!_pos res.circles j hj] at same
    exact indexNodup ndB hi hj same
  · rintro rfl
    exact (closedComponents_connected rows g).mp ⟨_,blocks ▸ hblock i hi,hv,hw⟩

theorem maskColor_constant (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) (mask : Nat) :
    Coloring (closedEdges rows) (maskColor res mask) := by
  intro x y he
  induction he with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge h =>
    obtain ⟨hx,hy⟩ := closedEdges_endpoints h
    obtain ⟨i,hi,hm⟩ := circleIndex_of_vertex rows res blocks hx
    obtain ⟨j,hj,hn⟩ := circleIndex_of_vertex rows res blocks hy
    rw [maskColor_on_circle rows res blocks mask hi hm, maskColor_on_circle rows res blocks mask hj hn,
      (circle_eq_connected rows res blocks hi hj hm hn).mp (.edge h)]

/-- A padded diagnostic mask is determined by its vertex coloring. -/
theorem maskColor_injective_on_fitting (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) {m k : Nat}
    (hm : MaskFits res m) (hk : MaskFits res k) (eq : maskColor res m = maskColor res k) : m = k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < res.circles.size
  · have inBlocks : res.circles[i]! ∈ closedComponents rows := by
      rw [← blocks, getElem!_pos res.circles i hi]
      exact Array.getElem_mem_toList hi
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty inBlocks)
    have h := congrFun eq v
    simpa only [maskColor_on_circle rows res blocks _ hi hv] using h
  · exact (hm i (Nat.le_of_not_gt hi)).trans (hk i (Nat.le_of_not_gt hi)).symm

end Jones.Khovanov.Diagnostics
