import Proofs.KhovanovIntegralIdempotentCircles
import Proofs.KhovanovIntegralIdempotentEdges
import Proofs.KhovanovUnreducedSaddle

namespace Jones.Khovanov.IntegralIdempotents

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents SaddleEnumeration
open BraidSaddleConnectivity SmoothingOrientation BraidFaceQuotient
open BraidCubeDifferential (leftSource rightSource)
open BarNatanConcreteSaddles (splitAt)

variable {n : Nat} {word : BraidWord n}

private theorem splitAt_iff (i : Fin word.length) (s : State word) :
    splitAt i s = true ↔ Connected (graph (orientedRows word s.bits)) (leftSource word i) (rightSource word i) :=
  sameCircle_iff_connected _ (leftSource_mem word s.bits i)

private theorem saddle_switch (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    splitAt i t = true ↔ splitAt i s ≠ true := by
  simp only [ne_eq, splitAt_iff]
  have next : orientedRows word t.bits = (orientedRows word s.bits).set i.val
      ((atCrossing word s.bits i).1, !(atCrossing word s.bits i).2) := by
    rw [raised]
    exact BraidCubeDifferential.rows_raise word s.bits i enabled
  rw [next]
  exact BarNatanGeometricSaddles.connected_sources_after_switch _ (rowAt_spec word s.bits i)

private theorem sameCircle_of_block {rs : ResolvedRows n} {c : List Vertex} {a x : Vertex}
    (hc : c ∈ closedComponents rs) (ha : a ∈ c) (hx : x ∈ c) : sameCircle rs a x = true := by
  exact List.any_eq_true.mpr ⟨c,hc,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr ha,List.contains_iff_mem.mpr hx⟩⟩

private theorem keepsPassive_congr {rs : ResolvedRows n} {a b : Vertex} {c : List Vertex}
    {u u' v v' : Vertex → Bool} (incident : ∀ x ∈ c, sameCircle rs a x = true ∨ sameCircle rs b x = true)
    (source : ∀ x ∉ c, u x = u' x) (target : ∀ x ∉ c, v x = v' x) :
    keepsPassive rs a b u v = keepsPassive rs a b u' v' := by
  unfold keepsPassive
  apply congrArg (closedVertices n rs.length).all
  funext x
  by_cases inside : x ∈ c
  · rcases incident x inside with hit | hit <;> simp [hit]
  · rw [source x inside, target x inside]

private theorem sum_attach {α : Type} (ls : List α) (f : α → Int) :
    (ls.attach.map (fun x => f x.val)).sum = (ls.map f).sum := by
  exact congrArg List.sum (List.attach_map_val (f := f) (l := ls))

private theorem signed_output_of_mixed_ordered (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (reverse : Bool) :
    let a := if reverse then rightSource word i else leftSource word i
    let b := if reverse then leftSource word i else rightSource word i
    s.color a = false → s.color b = true →
    let rs := rows word s.bits
    let cs := closedComponents rs
    (cs |> labelings |>.attach |>.map (fun l =>
      tensor toMonomial cs s.color (vertexColor l.val) * signedEdge i ⟨s.bits,l.val,l.property⟩ t)).sum = 0 := by
  dsimp only
  intro neg pos
  let left := leftSource word i
  let right := rightSource word i
  let a := if reverse then right else left
  let b := if reverse then left else right
  let rs := rows word s.bits
  let cs := closedComponents rs
  have distinct : s.color left ≠ s.color right := by
    cases reverse
    · rw [show s.color left = false from neg, show s.color right = true from pos]
      decide
    · rw [show s.color left = true from pos, show s.color right = false from neg]
      decide
  have mergeAt : splitAt i s = false := Bool.eq_false_iff.mpr fun h => distinct (s.colored ((splitAt_iff i s).mp h))
  have sameOut : t.color left = t.color right := t.colored ((splitAt_iff i t).mp
    ((saddle_switch i s t enabled raised).mpr (by simp [mergeAt])))
  have gridA : a ∈ closedVertices n rs.length := by
    cases reverse
    · exact leftSource_mem word s.bits i
    · exact rightSource_mem word s.bits i
  have gridB : b ∈ closedVertices n rs.length := by
    cases reverse
    · exact rightSource_mem word s.bits i
    · exact leftSource_mem word s.bits i
  obtain ⟨ca,ha,inA,_⟩ := closedComponents_unique_block rs gridA
  obtain ⟨cb,hb,inB,_⟩ := closedComponents_unique_block rs gridB
  let keep (l : Labeling) := if keepsPassive rs left right (vertexColor l) t.color then CubeSigns.edgeSign s.bits i else 0
  have keepToggle (l : Labeling) (hl : l ∈ labelings cs) : keep (toggleCircle ca l) = keep l := by
    unfold keep
    rw [keepsPassive_congr (c := ca) (u' := vertexColor l) (v' := t.color)]
    · intro x hx
      have hit := sameCircle_of_block ha inA hx
      cases reverse
      · exact .inl hit
      · exact .inr hit
    · intro x hx
      rw [vertexColor_toggleCircle rs ha hl, ite_eq_right hx]
    · intro _ _
      rfl
  have compare (l : {l // l ∈ labelings cs}) : signedEdge i ⟨s.bits,l.val,l.property⟩ t =
      keep l.val * merge (vertexColor l.val a) (vertexColor l.val b) (t.color a) := by
    rw [signedEdge_on i ⟨s.bits,l.val,l.property⟩ t enabled raised]
    change keep l.val * localRule (splitAt i s) (vertexColor l.val left) (vertexColor l.val right)
        (t.color left) (t.color right) = _
    rw [mergeAt, localRule]
    cases reverse
    · rfl
    · change _ = keep l.val * merge (vertexColor l.val right) (vertexColor l.val left) (t.color right)
      rw [merge_twist (vertexColor l.val right), ← sameOut]
      rfl
  change ((labelings cs).attach.map _).sum = 0
  simp only [compare]
  rw [sum_attach (labelings cs) (fun l => tensor toMonomial cs s.color (vertexColor l) *
    (keep l * merge (vertexColor l a) (vertexColor l b) (t.color a)))]
  exact merge_mixed_resolution_sum rs s.valid ha hb inA inB neg pos (t.color a) keep keepToggle

/-- A signed uphill saddle vanishes on the expanded idempotent vector
if the two source circles have different colors. -/
theorem signed_output_of_mixed (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (mixed : s.color (leftSource word i) ≠ s.color (rightSource word i)) :
    let cs := closedComponents (rows word s.bits)
    ((labelings cs).attach.map (fun l => tensor toMonomial cs s.color (vertexColor l.val) *
      signedEdge i ⟨s.bits,l.val,l.property⟩ t)).sum = 0 := by
  cases a : s.color (leftSource word i) <;> cases b : s.color (rightSource word i)
  · exact (mixed (a.trans b.symm)).elim
  · exact signed_output_of_mixed_ordered i s t enabled raised false a b
  · exact signed_output_of_mixed_ordered i s t enabled raised true b a
  · exact (mixed (a.trans b.symm)).elim

private theorem signed_input_to_mixed_ordered (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (reverse : Bool) :
    let a := if reverse then rightSource word i else leftSource word i
    let b := if reverse then leftSource word i else rightSource word i
    t.color a = false → t.color b = true →
    let cs := closedComponents (rows word t.bits)
    ((labelings cs).attach.map (fun l => tensor fromMonomial cs (vertexColor l.val) t.color *
      signedEdge i s ⟨t.bits,l.val,l.property⟩)).sum = 0 := by
  dsimp only
  intro neg pos
  let left := leftSource word i
  let right := rightSource word i
  let a := if reverse then right else left
  let b := if reverse then left else right
  let before := rows word s.bits
  let fine := rows word t.bits
  let cs := closedComponents fine
  have distinct : t.color left ≠ t.color right := by
    cases reverse
    · rw [show t.color left = false from neg, show t.color right = true from pos]
      decide
    · rw [show t.color left = true from pos, show t.color right = false from neg]
      decide
  have mergeAt : splitAt i t = false := Bool.eq_false_iff.mpr fun h => distinct (t.colored ((splitAt_iff i t).mp h))
  have split : splitAt i s = true := by
    apply Classical.byContradiction
    intro no
    exact Bool.false_ne_true (mergeAt.symm.trans ((saddle_switch i s t enabled raised).mpr no))
  have joined := (splitAt_iff i s).mp split
  have gridA : a ∈ closedVertices n fine.length := by
    cases reverse
    · exact leftSource_mem word t.bits i
    · exact rightSource_mem word t.bits i
  have gridB : b ∈ closedVertices n fine.length := by
    cases reverse
    · exact rightSource_mem word t.bits i
    · exact leftSource_mem word t.bits i
  obtain ⟨ca,ha,inA,_⟩ := closedComponents_unique_block fine gridA
  obtain ⟨cb,hb,inB,_⟩ := closedComponents_unique_block fine gridB
  have passive := UnreducedCube.passive_circles_of_edge s.bits i enabled
  dsimp only at passive
  rw [← raised] at passive
  have connectedLeft (x : Vertex) (hx : x ∈ cb) : Connected (closedEdges before) left x := by
    have hit := (sameCircle_iff_connected fine gridB).mp (sameCircle_of_block hb inB hx)
    have active : ¬ outsideSaddle (graph (orientedRows word t.bits)) left right x := by
      intro unchanged
      cases reverse
      · exact unchanged.2 hit
      · exact unchanged.1 hit
    by_cases atLeft : Connected (closedEdges before) left x
    · exact atLeft
    by_cases atRight : Connected (closedEdges before) right x
    · exact joined.trans atRight
    exact (active ((passive.1 x).mp ⟨atLeft,atRight⟩)).elim
  let keep (l : Labeling) := if keepsPassive before left right s.color (vertexColor l) then CubeSigns.edgeSign s.bits i else 0
  have keepToggle (l : Labeling) (hl : l ∈ labelings cs) : keep (toggleCircle cb l) = keep l := by
    unfold keep
    rw [keepsPassive_congr (c := cb) (u' := s.color) (v' := vertexColor l)]
    · intro x hx
      exact .inl ((sameCircle_iff_connected before (leftSource_mem word s.bits i)).mpr (connectedLeft x hx))
    · intro _ _
      rfl
    · intro x hx
      rw [vertexColor_toggleCircle fine hb hl, ite_eq_right hx]
  have markedInput : mark ∈ cb → s.color left = true := fun hm =>
    (s.colored (connectedLeft mark hm)).trans (vertexColor_mark _ s.valid)
  have compare (l : {l // l ∈ labelings cs}) : signedEdge i s ⟨t.bits,l.val,l.property⟩ =
      keep l.val * IntegralIdempotents.split (s.color left) (vertexColor l.val a) (vertexColor l.val b) := by
    rw [signedEdge_on i s ⟨t.bits,l.val,l.property⟩ enabled raised]
    change keep l.val * localRule (splitAt i s) (s.color left) (s.color right)
        (vertexColor l.val left) (vertexColor l.val right) = _
    rw [split, localRule]
    cases reverse
    · rfl
    · change _ = keep l.val * IntegralIdempotents.split (s.color left) (vertexColor l.val right) (vertexColor l.val left)
      rw [split_twist (s.color left) (vertexColor l.val right)]
      rfl
  change ((labelings cs).attach.map _).sum = 0
  simp only [compare]
  rw [sum_attach (labelings cs) (fun l => tensor fromMonomial cs (vertexColor l) t.color *
    (keep l * IntegralIdempotents.split (s.color left) (vertexColor l a) (vertexColor l b)))]
  exact split_mixed_resolution_sum fine t.valid ha hb inA inB neg pos (s.color left) markedInput keep keepToggle

/-- A signed uphill saddle has zero coefficient in a target
idempotent coordinate with different colors on the two target circles. -/
theorem signed_input_to_mixed (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i)
    (mixed : t.color (leftSource word i) ≠ t.color (rightSource word i)) :
    let cs := closedComponents (rows word t.bits)
    ((labelings cs).attach.map (fun l => tensor fromMonomial cs (vertexColor l.val) t.color *
      signedEdge i s ⟨t.bits,l.val,l.property⟩)).sum = 0 := by
  cases a : t.color (leftSource word i) <;> cases b : t.color (rightSource word i)
  · exact (mixed (a.trans b.symm)).elim
  · exact signed_input_to_mixed_ordered i s t enabled raised false a b
  · exact signed_input_to_mixed_ordered i s t enabled raised true b a
  · exact (mixed (a.trans b.symm)).elim

end Jones.Khovanov.IntegralIdempotents
