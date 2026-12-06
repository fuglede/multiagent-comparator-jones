import Proofs.SingletonCutCircles
import Proofs.ResolutionThreeRoutings

/-! Gluing two adjacent resolution blocks along one shared strand. -/

namespace Jones.SingletonCut

open ClosureRowEdges ComponentGraph ResolutionComponents ResolutionColumnInterval

variable {left right : Nat}

/-- Place the smaller resolution blocks on consecutive row intervals
and identify the last column of the first block with the first column of the second. -/
def overlapRows (low : Rows left) (high : Rows right) : Rows (left + right) :=
  low.map (liftRow 0 (by omega)) ++ high.map (liftRow left (by omega))

private theorem crossed_count (low : Rows left) (high : Rows right)
    (lowOne : componentCount low = 1) (highOne : componentCount high = 1)
    (capOne : componentCount (rows .capCup low high) = 1) :
    componentCount (rows .crossed low high) = 1 := by
  let rest := low.map (lowRow (right := right)) ++ high.map (highRow (left := left))
  have choices := ResolutionThreeRoutings.three_counts [] rest (seam left right)
  change (componentCount (rows .vertical low high) = componentCount (rows .capCup low high) + 1 ∧ _) ∨
    _ ∨ _ at choices
  have vertical := count_vertical low high
  rw [lowOne, highOne] at vertical
  change _ ∨
    (componentCount (rows .capCup low high) = componentCount (rows .vertical low high) + 1 ∧
      componentCount (rows .vertical low high) = componentCount (rows .crossed low high)) ∨
    (componentCount (rows .crossed low high) = componentCount (rows .vertical low high) + 1 ∧
      componentCount (rows .vertical low high) = componentCount (rows .capCup low high)) at choices
  rcases choices with ⟨_, equal⟩ | ⟨eq, _⟩ | ⟨_, eq⟩
  · exact equal.symm.trans capOne
  · omega
  · omega

private def collapseSeam (cut middle last : Nat) (v : Vertex) : Vertex :=
  if v.2 < cut then
    (v.1 - 1, v.2)
  else if v.2 = cut then
    (if v.1 = 0 then middle else min (v.1 - 1) middle, cut)
  else if v.2 = cut + 1 then
    (if v.1 = 0 then last else max (v.1 - 1) middle, cut)
  else
    (v.1 - 1, v.2 - 1)

private theorem collapseSeam_low (cut middle last r c : Nat)
    (time : r ≤ middle) (column : c ≤ cut) :
    collapseSeam cut middle last (r + 1, c) = (r, c) := by
  by_cases below : c < cut
  · simp [collapseSeam, below]
  · have eq : c = cut := by omega
    subst c
    simp [collapseSeam, Nat.min_eq_left time]

private theorem collapseSeam_high (cut middle last r c : Nat)
    (time : middle ≤ r) (column : cut + 1 ≤ c) :
    collapseSeam cut middle last (r + 1, c) = (r, c - 1) := by
  by_cases shared : c = cut + 1
  · subst c
    simp [collapseSeam, Nat.max_eq_left time, show ¬ cut + 1 < cut from by omega]
  · have beyond : ¬ c < cut := by omega
    have ne : c ≠ cut := by omega
    simp [collapseSeam, beyond, ne, shared]

private def project (low : Rows left) (high : Rows right) : Vertex → Vertex :=
  collapseSeam left low.length (low.length + high.length)

private theorem project_low_edge (low : Rows left) (high : Rows right) {r : Nat}
    (hr : r < low.length) {e : Edge}
    (member : e ∈ rowEdges (r + 1) (lowRow (right := right) low[r]).1 low[r].2) :
    Connected (closedEdges (overlapRows low high)) (project low high e.1) (project low high e.2) := by
  let lower : Fin (left + right) := (liftRow 0 (by omega) low[r]).1
  have index : lower.val = low[r].1.val := by simp [lower, liftRow]
  have wideIndex : (lowRow (right := right) low[r]).1.val = low[r].1.val := by simp [lowRow, liftRow]
  have existsRow : r < (overlapRows low high).length := by simp [overlapRows]; omega
  have row : (overlapRows low high)[r] = (lower, low[r].2) := by
    simp only [overlapRows]
    rw [List.getElem_append_left (by simpa only [List.length_map] using hr), List.getElem_map]
    rfl
  have embedEdge {x y : Vertex} (he : (x,y) ∈ rowEdges r lower low[r].2) :
      Connected (closedEdges (overlapRows low high)) x y := by
    apply Connected.edge (has_row_edge _ existsRow _)
    rwa [row]
  rcases (row_mem_iff _ _ _).mp member with active | ⟨c, hc, h₁, h₂, rfl⟩
  · rw [wideIndex] at active
    have bound := low[r].1.isLt
    have first (t : Nat) (ht : t ≤ low.length) :
        project low high (t + 1, low[r].1.val) = (t, low[r].1.val) :=
      collapseSeam_low _ _ _ _ _ ht (by omega)
    have second (t : Nat) (ht : t ≤ low.length) :
        project low high (t + 1, low[r].1.val + 1) = (t, low[r].1.val + 1) :=
      collapseSeam_low _ _ _ _ _ ht (by omega)
    cases route : low[r].2 <;>
      simp only [route, localPair, through, List.mem_cons, List.not_mem_nil, or_false] at active <;>
      rcases active with rfl | rfl <;>
      simp only [first _ (Nat.le_of_lt hr), second _ (Nat.le_of_lt hr),
        first _ hr, second _ hr] <;> apply embedEdge <;> rw [route] <;>
      apply (row_mem_iff _ _ _).mpr <;> exact .inl (by simp [localPair, through, index])
  · rw [wideIndex] at h₁ h₂
    by_cases inside : c ≤ left
    · simp only [through, project, collapseSeam_low _ _ _ _ _ (Nat.le_of_lt hr) inside,
        collapseSeam_low _ _ _ _ _ hr inside]
      exact embedEdge ((row_mem_iff _ _ _).mpr (.inr ⟨c, by omega, by simpa [index], by simpa [index], rfl⟩))
    · by_cases shared : c = left + 1
      · subst c
        simp only [through, project, collapseSeam, show ¬ left + 1 < left by omega,
          show left + 1 ≠ left by omega, ↓reduceIte, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          Nat.add_sub_cancel, Nat.max_eq_right (Nat.le_of_lt hr), Nat.max_eq_right hr]
        exact .refl _
      · have highCol : left + 1 < c := by omega
        have beyond : ¬ c < left := by omega
        have ne : c ≠ left := by omega
        simp only [through, project, collapseSeam, beyond, ne, shared, ↓reduceIte, Nat.add_sub_cancel]
        exact embedEdge ((row_mem_iff _ _ _).mpr
          (.inr ⟨c - 1, by omega, by rw [index]; omega, by rw [index]; omega, rfl⟩))

private theorem project_high_edge (low : Rows left) (high : Rows right) {r : Nat}
    (hr : r < high.length) {e : Edge}
    (member : e ∈ rowEdges (low.length + r + 1) (highRow (left := left) high[r]).1 high[r].2) :
    Connected (closedEdges (overlapRows low high)) (project low high e.1) (project low high e.2) := by
  let time := low.length + r
  let upper : Fin (left + right) := (liftRow left (by omega) high[r]).1
  have above : left ≤ upper.val := by simp [upper, liftRow]
  have wideIndex : (highRow (left := left) high[r]).1.val = upper.val + 1 := by
    simp [highRow, upper, liftRow, Nat.add_assoc]
  have existsRow : time < (overlapRows low high).length := by simp [overlapRows, time, hr]
  have row : (overlapRows low high)[time] = (upper, high[r].2) := by
    simp only [overlapRows]
    rw [List.getElem_append_right (by simp [time]), List.getElem_map]
    simp [time, upper, liftRow]
  have embedEdge {x y : Vertex} (he : (x,y) ∈ rowEdges time upper high[r].2) :
      Connected (closedEdges (overlapRows low high)) x y := by
    apply Connected.edge (has_row_edge _ existsRow _)
    rwa [row]
  change e ∈ rowEdges (time + 1) _ _ at member
  rcases (row_mem_iff _ _ _).mp member with active | ⟨c, hc, h₁, h₂, rfl⟩
  · rw [wideIndex] at active
    have first (t : Nat) (ht : low.length ≤ t) :
        project low high (t + 1, upper.val + 1) = (t, upper.val) :=
      collapseSeam_high _ _ _ _ _ ht (by omega)
    have second (t : Nat) (ht : low.length ≤ t) :
        project low high (t + 1, upper.val + 1 + 1) = (t, upper.val + 1) :=
      collapseSeam_high _ _ _ _ _ ht (by omega)
    have timeLow : low.length ≤ time := by simp [time]
    have later : low.length ≤ time + 1 := by omega
    cases route : high[r].2 <;>
      simp only [route, localPair, through, List.mem_cons, List.not_mem_nil, or_false] at active <;>
      rcases active with rfl | rfl <;>
      simp only [first _ timeLow, second _ timeLow, first _ later, second _ later] <;>
      apply embedEdge <;> rw [route] <;> apply (row_mem_iff _ _ _).mpr <;>
      exact .inl (by simp [localPair, through])
  · rw [wideIndex] at h₁ h₂
    have timeLow : low.length ≤ time := by simp [time]
    have later : low.length ≤ time + 1 := by omega
    by_cases inside : left + 1 ≤ c
    · simp only [through, project, collapseSeam_high _ _ _ _ _ timeLow inside,
        collapseSeam_high _ _ _ _ _ later inside]
      exact embedEdge ((row_mem_iff _ _ _).mpr (.inr ⟨c - 1, by omega, by omega, by omega, rfl⟩))
    · by_cases shared : c = left
      · subst c
        simp only [through, project, collapseSeam, Nat.lt_irrefl, ↓reduceIte,
          Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel,
          Nat.min_eq_right timeLow, Nat.min_eq_right later]
        exact .refl _
      · have below : c < left := by omega
        simp only [through, project, collapseSeam, below, ↓reduceIte, Nat.add_sub_cancel]
        exact embedEdge ((row_mem_iff _ _ _).mpr (.inr ⟨c, by omega, by omega, by omega, rfl⟩))

private theorem project_seam_edge (low : Rows left) (high : Rows right)
    {e : Edge} (member : e ∈ rowEdges 0 (seam left right) .crossed) :
    Connected (closedEdges (overlapRows low high)) (project low high e.1) (project low high e.2) := by
  rcases (row_mem_iff _ _ _).mp member with active | ⟨c, _, h₁, h₂, rfl⟩
  · simp only [seam, localPair, List.mem_cons, List.not_mem_nil, or_false] at active
    rcases active with rfl | rfl
    · simp [project, collapseSeam, show ¬ left + 1 < left by omega]
      exact .refl _
    · have closurePath := Connected.edge (has_closure (overlapRows low high) (c := left) (by omega))
      simpa [closure, overlapRows, project, collapseSeam, show ¬ left + 1 < left by omega] using closurePath
  · change c ≠ left at h₁
    change c ≠ left + 1 at h₂
    by_cases below : c < left <;> simp [through, project, collapseSeam, below, h₁, h₂] <;> exact .refl _

private theorem project_closure (low : Rows left) (high : Rows right)
    {c : Nat} (hc : c ≤ left + right + 1) :
    Connected (closedEdges (overlapRows low high))
      (project low high ((rows .crossed low high).length,c)) (project low high (0,c)) := by
  let last := low.length + high.length
  have length : (rows .crossed low high).length = last + 1 := by simp [rows, last]
  have newClosure (d : Nat) (hd : d ≤ left + right) :
      Connected (closedEdges (overlapRows low high)) (last,d) (0,d) := by
    simpa [closure, overlapRows, last] using Connected.edge (has_closure (overlapRows low high) hd)
  rw [length]
  by_cases below : c < left
  · simpa [project, collapseSeam, below, last] using newClosure c (by omega)
  · by_cases atLeft : c = left
    · subst c
      simp [project, collapseSeam, last]
      exact .refl _
    · by_cases atRight : c = left + 1
      · subst c
        simp [project, collapseSeam, below, last]
        exact .refl _
      · simpa [project, collapseSeam, below, atLeft, atRight, last] using newClosure (c - 1) (by omega)

private theorem project_edge (low : Rows left) (high : Rows right)
    {e : Edge} (member : e ∈ closedEdges (rows .crossed low high)) :
    Connected (closedEdges (overlapRows low high)) (project low high e.1) (project low high e.2) := by
  rcases (closed_edge_cases _).mp member with ⟨r, hr, h⟩ | ⟨c, hc, rfl⟩
  · cases r with
    | zero => exact project_seam_edge low high h
    | succ r =>
      by_cases lower : r < low.length
      · have rowEq : (rows .crossed low high)[r+1] = lowRow (right := right) low[r] := by
          simp only [rows, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simpa only [List.length_map] using lower), List.getElem_map]
        rw [rowEq] at h
        exact project_low_edge low high lower h
      · let j := r - low.length
        have upper : j < high.length := by
          simp only [rows, List.length_cons, List.length_append, List.length_map] at hr
          dsimp [j]
          omega
        have rowEq : (rows .crossed low high)[r+1] = highRow (left := left) high[j] := by
          simp only [rows, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simpa only [List.length_map] using Nat.le_of_not_gt lower),
            List.getElem_map]
          simp [j]
        have time : low.length + j = r := by dsimp [j]; omega
        rw [rowEq] at h
        exact project_high_edge low high upper (by simpa only [time, highRow, liftRow] using h)
  · exact project_closure low high hc

private theorem project_surjective (low : Rows left) (high : Rows right)
    (v : Vertex) (hv : v ∈ closedVertices (left + right) (overlapRows low high).length) :
    ∃ x ∈ closedVertices (left + right + 1) (rows .crossed low high).length,
      project low high x = v := by
  obtain ⟨r,c⟩ := v
  obtain ⟨height, width⟩ := mem_closedVertices.mp hv
  simp only [overlapRows, List.length_append, List.length_map] at height
  have lift (d : Nat) (hd : d ≤ left + right + 1) :
      (r + 1,d) ∈ closedVertices (left + right + 1) (rows .crossed low high).length := by
    apply mem_closedVertices.mpr
    simp only [rows, List.length_cons, List.length_append, List.length_map]
    exact ⟨by omega, hd⟩
  by_cases below : c < left
  · exact ⟨_, lift c (by omega), by simp [project, collapseSeam, below]⟩
  · by_cases shared : c = left
    · subst c
      by_cases early : r ≤ low.length
      · exact ⟨_, lift left (by omega), collapseSeam_low _ _ _ _ _ early (by omega)⟩
      · exact ⟨_, lift (left + 1) (by omega), collapseSeam_high _ _ _ _ _ (by omega) (by omega)⟩
    · have highCol : left < c := by omega
      exact ⟨_, lift (c + 1) (by omega), by
        simp [project, collapseSeam, shared, show ¬ c + 1 < left by omega, show c + 1 ≠ left by omega]⟩

private theorem small_count_of_connected (rs : Rows n)
    (conn : ∀ x ∈ closedVertices n rs.length, Connected (closedEdges rs) (0,0) x) :
    componentCount rs = 1 := by
  obtain ⟨b, hb, mark, _⟩ := marked_vertex_unique_block rs
  have flat := closedComponents_flatten_perm rs
  have nd := flat.nodup_iff.mpr (closedVertices_nodup n rs.length)
  have every (a : List Vertex) (ha : a ∈ closedComponents rs) : a = b := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty ha)
    have hxGrid := flat.mem_iff.mp (List.mem_flatten.mpr ⟨a, ha, hx⟩)
    have markGrid : (0,0) ∈ closedVertices n rs.length := by simp [mem_closedVertices]
    obtain ⟨d, hd, hm, hdx⟩ := (closedComponents_connected rs markGrid).mpr (conn x hxGrid)
    exact (component_eq_of_mem _ nd ha hd hx hdx).trans (component_eq_of_mem _ nd hd hb hm mark)
  have one : closedComponents rs = [b] := by
    cases h : closedComponents rs with
    | nil => simp [h] at hb
    | cons a rest =>
      have ab := every a (by simp [h])
      subst a
      rw [h, List.flatten_cons, List.nodup_append] at nd
      cases rest with
      | nil => rfl
      | cons c tail =>
        have cb := every c (by simp [h])
        subst c
        exact (nd.2.2 (0,0) mark (0,0) (by simp [mark]) rfl).elim
  rw [← closedComponents_length, one]
  rfl

/-- The overlap of two one-circle resolutions has one circle when
a cap-and-cup seam joins the two circles into one. -/
theorem count_overlap_one (low : Rows left) (high : Rows right)
    (lowOne : componentCount low = 1) (highOne : componentCount high = 1)
    (capOne : componentCount (rows .capCup low high) = 1) :
    componentCount (overlapRows low high) = 1 := by
  have one := crossed_count low high lowOne highOne capOne
  apply small_count_of_connected
  intro v hv
  obtain ⟨x, hx, root⟩ := project_surjective low high (0,0) (by simp [mem_closedVertices])
  obtain ⟨y, hy, dest⟩ := project_surjective low high v hv
  have linked := closed_connected_of_count_one _ one hx hy
  rw [← root, ← dest]
  exact linked.map (project low high) _ _ (fun _ => project_edge low high)

end Jones.SingletonCut
