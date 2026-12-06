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

private theorem component_grid {bits : Fin word.length → Bool} {circle : List Vertex}
    (hc : circle ∈ closedComponents (rows word bits)) {x : Vertex} (hx : x ∈ circle) :
    x ∈ closedVertices n word.length := by
  simpa [rows] using (closedComponents_flatten_perm (rows word bits)).mem_iff.mp
    (List.mem_flatten.mpr ⟨circle, hc, hx⟩)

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

/-- Changing an X circle to 1 gives a unique unreduced enhancement. -/
theorem existsUnique_raiseOn (s : State word) (circle : List Vertex)
    (hc : circle ∈ closedComponents (rows word s.1.bits))
    (source : ∀ x ∈ circle, color s x = true) :
    ∃ t : State word, circle ∈ raisingCircles s t ∧
      ∀ r : State word, circle ∈ raisingCircles s r → r = t := by
  let c : Vertex → Bool := fun x => !circle.contains x && color s x
  let edges := closedEdges (rows word s.1.bits)
  have closedUnderPaths {x y : Vertex} (path : Connected edges x y) (hx : x ∈ circle) : y ∈ circle := by
    have xGrid := component_grid hc hx
    have grid : x ∈ closedVertices n (rows word s.1.bits).length := by simpa [rows] using xGrid
    obtain ⟨block, hb, hxb, hyb⟩ := (closedComponents_connected (rows word s.1.bits) grid).mpr path
    obtain ⟨d, _, _, unique⟩ := closedComponents_unique_block (rows word s.1.bits) grid
    have same := (unique block hb hxb).trans (unique circle hc hx).symm
    exact same ▸ hyb
  have constant : Coloring edges c := by
    intro x y path
    have membership : circle.contains x = circle.contains y := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      exact ⟨closedUnderPaths path, closedUnderPaths path.symm⟩
    simp only [c, membership, colored s path]
  have padding : ∀ x ∉ closedVertices n word.length, c x = false := by
    intro x outside
    simp [c, padded s x outside]
  obtain ⟨t, bits, colorEq⟩ := exists_color s.1.bits c constant padding
  refine ⟨t, (mem_raisingCircles_iff s t circle).mpr ⟨bits.symm, hc, source, colorEq⟩, ?_⟩
  intro r hr
  obtain ⟨rBits, _, _, rColor⟩ := (mem_raisingCircles_iff s r circle).mp hr
  apply toEnhancement_injective
  exact Prod.ext (rBits.symm.trans bits.symm) (rColor.trans colorEq.symm)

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
  have nd : (raisingCircles s t).Nodup := by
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
