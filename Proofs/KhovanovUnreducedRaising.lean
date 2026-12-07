import Proofs.KhovanovUnreducedCube

/-! The operator that changes one circle from X to 1 in the unreduced
braid cube. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph ConcreteCube CutPermutation ResolutionComponents ChainBasis Pivot Linearization

variable {n : Nat} {word : BraidWord n}

private def raisesOn (s t : State word) (circle : List Vertex) : Bool :=
  (circle.all (color s)) && (closedVertices n word.length).all (fun x =>
    color t x == (!circle.contains x && color s x))

/-- Circles whose single label change takes the source to the target. -/
def raisingCircles (s t : State word) : List (List Vertex) :=
  if (List.finRange word.length).all (fun i => s.1.bits i == t.1.bits i) then
    (closedComponents (rows word s.1.bits)).filter (raisesOn s t)
  else []

theorem component_grid {bits : Fin word.length → Bool} {circle : List Vertex}
    (hc : circle ∈ closedComponents (rows word bits)) {x : Vertex} (hx : x ∈ circle) :
    x ∈ closedVertices n word.length := by
  simpa [rows] using (closedComponents_flatten_perm (rows word bits)).mem_iff.mp
    (List.mem_flatten.mpr ⟨circle, hc, hx⟩)

theorem mem_component_iff_connected {bits : Fin word.length → Bool} {circle : List Vertex}
    (hc : circle ∈ closedComponents (rows word bits)) {x y : Vertex} (hx : x ∈ circle) :
    y ∈ circle ↔ Connected (closedEdges (rows word bits)) x y := by
  have grid : x ∈ closedVertices n (rows word bits).length := by simpa [rows] using component_grid hc hx
  constructor
  · intro hy
    exact (closedComponents_connected (rows word bits) grid).mp ⟨circle, hc, hx, hy⟩
  · intro path
    obtain ⟨block, hb, hxb, hyb⟩ := (closedComponents_connected (rows word bits) grid).mpr path
    obtain ⟨d, _, _, unique⟩ := closedComponents_unique_block (rows word bits) grid
    have same := (unique block hb hxb).trans (unique circle hc hx).symm
    exact same ▸ hyb

/-- Outside the chosen circle the coloring is unchanged, and the
resolution is fixed. The equality of padded functions includes the
vertices outside the grid. -/
theorem mem_raisingCircles_iff (s t : State word) (circle : List Vertex) :
    circle ∈ raisingCircles s t ↔ s.1.bits = t.1.bits ∧
      circle ∈ closedComponents (rows word s.1.bits) ∧
      (∀ x ∈ circle, color s x = true) ∧
      color t = fun x => !circle.contains x && color s x := by
  have test : ((List.finRange word.length).all fun i => s.1.bits i == t.1.bits i) = true ↔
      s.1.bits = t.1.bits := by
    simp [List.all_eq_true, funext_iff]
  by_cases bits : s.1.bits = t.1.bits
  · rw [raisingCircles, ite_eq_left (test.mpr bits)]
    simp only [List.mem_filter, raisesOn, bits, true_and,
      Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, source, target⟩
      refine ⟨hc, source, funext ?_⟩
      intro x
      by_cases inside : x ∈ closedVertices n word.length
      · exact target x inside
      · rw [padded t x inside, padded s x inside, Bool.and_false]
    · rintro ⟨hc, source, target⟩
      exact ⟨hc, source, fun x _ => congrFun target x⟩
  · have off := Bool.eq_false_iff.mpr (fun h => bits (test.mp h))
    simp [raisingCircles, off, bits]

/-- A raise replaces X by 1 at every vertex of the selected circle and
leaves every other label fixed. -/
theorem mem_raisingCircles_iff_labels (s t : State word) (circle : List Vertex) :
    circle ∈ raisingCircles s t ↔ s.1.bits = t.1.bits ∧
      circle ∈ closedComponents (rows word s.1.bits) ∧
      (∀ x ∈ circle, color s x = true ∧ color t x = false) ∧
      (∀ x ∉ circle, color s x = color t x) := by
  rw [mem_raisingCircles_iff]
  constructor
  · rintro ⟨bits, hc, on, target⟩
    refine ⟨bits, hc, fun x hx => ⟨on x hx, ?_⟩, fun x hx => ?_⟩
    · simpa [hx] using congrFun target x
    · simpa [hx] using (congrFun target x).symm
  · rintro ⟨bits, hc, on, off⟩
    refine ⟨bits, hc, fun x hx => (on x hx).1, funext ?_⟩
    intro x
    by_cases hx : x ∈ circle
    · simp [hx, (on x hx).2]
    · simpa [hx] using (off x hx).symm

private theorem exists_recolored (s : State word) (circle : List Vertex) (label : Bool)
    (hc : circle ∈ closedComponents (rows word s.1.bits)) :
    ∃ t : State word, t.1.bits = s.1.bits ∧
      (∀ x ∈ circle, color t x = label) ∧ (∀ x ∉ circle, color t x = color s x) := by
  let c : Vertex → Bool := fun x => if circle.contains x then label else color s x
  have constant : Coloring (closedEdges (rows word s.1.bits)) c := by
    intro x y path
    have membership : circle.contains x = circle.contains y := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      exact ⟨fun hx => (mem_component_iff_connected hc hx).mpr path,
        fun hy => (mem_component_iff_connected hc hy).mpr path.symm⟩
    simp only [c, membership, colored s path]
  have padding : ∀ x ∉ closedVertices n word.length, c x = false := by
    intro x outside
    have away : x ∉ circle := fun h => outside (component_grid hc h)
    simp [c, away, padded s x outside]
  obtain ⟨t, bits, colorEq⟩ := exists_color s.1.bits c constant padding
  exact ⟨t, bits, fun x hx => by simp [colorEq, c, hx], fun x hx => by simp [colorEq, c, hx]⟩

/-- Changing an X circle to 1 gives a unique unreduced enhancement. -/
theorem existsUnique_raiseOn (s : State word) (circle : List Vertex)
    (hc : circle ∈ closedComponents (rows word s.1.bits))
    (source : ∀ x ∈ circle, color s x = true) :
    ∃ t : State word, circle ∈ raisingCircles s t ∧
      ∀ r : State word, circle ∈ raisingCircles s r → r = t := by
  obtain ⟨t, bits, on, off⟩ := exists_recolored s circle false hc
  have member := (mem_raisingCircles_iff_labels s t circle).mpr
    ⟨bits.symm, hc, fun x hx => ⟨source x hx, on x hx⟩, fun x hx => (off x hx).symm⟩
  refine ⟨t, member, ?_⟩
  intro r hr
  obtain ⟨rBits, _, _, rColor⟩ := (mem_raisingCircles_iff s r circle).mp hr
  have tColor := ((mem_raisingCircles_iff s t circle).mp member).2.2.2
  apply toEnhancement_injective
  exact Prod.ext (rBits.symm.trans bits.symm) (rColor.trans tColor.symm)

/-- The predecessor of a 1-labeled circle under a raise is uniquely
determined by the resulting enhancement and the changed circle. -/
theorem existsUnique_beforeRaise (t : State word) (circle : List Vertex)
    (hc : circle ∈ closedComponents (rows word t.1.bits))
    (target : ∀ x ∈ circle, color t x = false) :
    ∃ s : State word, circle ∈ raisingCircles s t ∧
      ∀ r : State word, circle ∈ raisingCircles r t → r = s := by
  obtain ⟨s, bits, on, off⟩ := exists_recolored t circle true hc
  have member := (mem_raisingCircles_iff_labels s t circle).mpr
    ⟨bits, by rwa [bits], fun x hx => ⟨on x hx, target x hx⟩, off⟩
  refine ⟨s, member, ?_⟩
  intro r hr
  obtain ⟨rBits, _, rOn, rOff⟩ := (mem_raisingCircles_iff_labels r t circle).mp hr
  apply toEnhancement_injective
  refine Prod.ext (rBits.trans bits.symm) (funext ?_)
  intro x
  by_cases hx : x ∈ circle
  · exact ((rOn x hx).1).trans (on x hx).symm
  · exact (rOff x hx).trans (off x hx).symm

theorem raisingCircles_nodup (s t : State word) : (raisingCircles s t).Nodup := by
  unfold raisingCircles
  split
  · apply List.Nodup.sublist List.filter_sublist
    have flatNodup := (closedComponents_flatten_perm (rows word s.1.bits)).nodup_iff.mpr
      (closedVertices_nodup n (rows word s.1.bits).length)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt eq
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
      (closedComponents_nonempty (List.getElem_mem hi))
    have disjoint := (List.pairwise_flatten.mp flatNodup).2
    exact (List.pairwise_iff_getElem.mp disjoint i j hi hj lt) x hx x (eq ▸ hx) rfl
  · simp

theorem raisingCircles_length_le_one (s t : State word) : (raisingCircles s t).length ≤ 1 := by
  have allSame : ∀ a ∈ raisingCircles s t, ∀ b ∈ raisingCircles s t, a = b := by
    intro a ha b hb
    obtain ⟨_, aComponent, aX, aChange⟩ := (mem_raisingCircles_iff s t a).mp ha
    obtain ⟨_, bComponent, _, bChange⟩ := (mem_raisingCircles_iff s t b).mp hb
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a (closedComponents_nonempty aComponent)
    have xGrid := component_grid aComponent hx
    have aTarget := congrFun aChange x
    have bTarget := congrFun bChange x
    simp [hx] at aTarget
    rw [aTarget, aX x hx, Bool.and_true] at bTarget
    have hxb : x ∈ b := by simpa [List.contains_iff_mem] using bTarget.symm
    obtain ⟨c, _, _, unique⟩ := closedComponents_unique_block (rows word s.1.bits) (by simpa [rows] using xGrid)
    exact (unique a aComponent hx).trans (unique b bComponent hxb).symm
  have nd := raisingCircles_nodup s t
  cases h : raisingCircles s t with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have equal := allSame a (by simp [h]) b (by simp [h])
      simp [h, equal] at nd

/-- Recolor an X circle to 1, summed over all circle choices. -/
def raiseLabels (v : Vector (State word)) : Vector (State word) :=
  fun t => sum (states word) fun s => v s && !(raisingCircles s t).isEmpty

theorem raiseLabels_add (u v : Vector (State word)) :
    raiseLabels (add u v) = add (raiseLabels u) (raiseLabels v) := by
  funext t
  simp only [raiseLabels, add, Bool.and_xor_distrib_right, sum_xor]

end Jones.Khovanov.UnreducedCube
