import Proofs.GraphComponentProjection

/-!
# Component counts of disjoint graphs

The component fold of a disjoint union keeps each side's partition.
-/

namespace Jones.ComponentGraph

open DirectedCutComponents

private def hits (e : Edge) (c : List Vertex) : Bool :=
  c.contains e.1 || c.contains e.2

private theorem join_splice (front back passive : Components) (e : Edge)
    (miss : e.1 ∉ passive.flatten ∧ e.2 ∉ passive.flatten) :
    joinComponents (front ++ passive ++ back) e =
      ((front.filter (hits e) ++ back.filter (hits e)).flatten ::
        front.filter (not ∘ hits e)) ++ passive ++ back.filter (not ∘ hits e) := by
  have off (c : List Vertex) (hc : c ∈ passive) : hits e c = false := by
    have h₁ : e.1 ∉ c := fun hm => miss.1 (List.mem_flatten.mpr ⟨c, hc, hm⟩)
    have h₂ : e.2 ∉ c := fun hm => miss.2 (List.mem_flatten.mpr ⟨c, hc, hm⟩)
    simp [hits, h₁, h₂]
  have remove : passive.filter (hits e) = [] :=
    List.filter_eq_nil_iff.mpr (fun c hc => by simp [off c hc])
  have keep : passive.filter (not ∘ hits e) = passive :=
    List.filter_eq_self.mpr (fun c hc => by simp [off c hc])
  change ((front ++ passive ++ back).partition (hits e)).1.flatten ::
    ((front ++ passive ++ back).partition (hits e)).2 = _
  rw [List.partition_eq_filter_filter]
  simp only [List.filter_append, remove, keep, List.nil_append, List.cons_append, List.append_assoc]

private theorem fold_splice_count (edges : List Edge) (front back passive : Components)
    (miss : ∀ e ∈ edges, e.1 ∉ passive.flatten ∧ e.2 ∉ passive.flatten) :
    (edges.foldl joinComponents (front ++ passive ++ back)).length =
      (edges.foldl joinComponents (front ++ back)).length + passive.length := by
  induction edges generalizing front back with
  | nil => simp only [List.foldl_nil, List.length_append]; omega
  | cons e edges ih =>
    simp only [List.foldl_cons]
    rw [join_splice front back passive e (miss e (by simp))]
    have plain := join_splice front back [] e (by simp)
    simp only [List.append_nil] at plain
    rw [plain]
    exact ih _ _ (fun d hd => miss d (List.mem_cons_of_mem _ hd))

private theorem fold_append_passive (edges : List Edge) (active passive : Components)
    (miss : ∀ e ∈ edges, e.1 ∉ passive.flatten ∧ e.2 ∉ passive.flatten) :
    edges.foldl joinComponents (active ++ passive) = edges.foldl joinComponents active ++ passive := by
  induction edges generalizing active with
  | nil => rfl
  | cons e edges ih =>
    have step := join_splice active [] passive e (miss e (by simp))
    have plain := join_splice active [] [] e (by simp)
    simp only [List.filter_nil, List.append_nil] at step plain
    rw [List.foldl_cons, List.foldl_cons, step, ← plain]
    exact ih _ (fun d hd => miss d (List.mem_cons_of_mem _ hd))

/-- The component counts of two disjoint graphs add. -/
theorem graphComponentCount_disjoint (xs ys : List Vertex) (left right : List Edge)
    (disjoint : ∀ x ∈ xs, x ∉ ys)
    (hl : ∀ e ∈ left, e.1 ∈ xs ∧ e.2 ∈ xs)
    (hr : ∀ e ∈ right, e.1 ∈ ys ∧ e.2 ∈ ys) :
    graphComponentCount (xs ++ ys) (left ++ right) =
      graphComponentCount xs left + graphComponentCount ys right := by
  have flat (vs : List Vertex) (es : List Edge) : (es.foldl joinComponents (singletons vs)).flatten.Perm vs := by
    simpa only [flatten_singletons] using fold_flatten_perm es (singletons vs)
  have passLeft (e : Edge) (he : e ∈ left) :
      e.1 ∉ (singletons ys).flatten ∧ e.2 ∉ (singletons ys).flatten := by
    have row := hl e he
    exact ⟨fun h => disjoint _ row.1 ((flat ys []).mem_iff.mp h),
      fun h => disjoint _ row.2 ((flat ys []).mem_iff.mp h)⟩
  have passRight (e : Edge) (he : e ∈ right) :
      e.1 ∉ (left.foldl joinComponents (singletons xs)).flatten ∧
        e.2 ∉ (left.foldl joinComponents (singletons xs)).flatten := by
    have row := hr e he
    exact ⟨fun h => disjoint _ ((flat xs left).mem_iff.mp h) row.1,
      fun h => disjoint _ ((flat xs left).mem_iff.mp h) row.2⟩
  unfold graphComponentCount
  rw [List.foldl_append, show singletons (xs ++ ys) = singletons xs ++ singletons ys from List.map_append,
    fold_append_passive _ _ _ passLeft]
  have counts := fold_splice_count right [] (singletons ys) (left.foldl joinComponents (singletons xs)) passRight
  simpa only [List.nil_append, Nat.add_comm] using counts

/-- Partition the vertices and edges using a predicate constant along every edge. -/
theorem graphComponentCount_partition (vs : List Vertex) (edges : List Edge) (p : Vertex → Bool)
    (nd : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs)
    (side : ∀ e ∈ edges, p e.1 = p e.2) :
    graphComponentCount vs edges =
      graphComponentCount (vs.filter p) (edges.filter fun e => p e.1) +
        graphComponentCount (vs.filter (not ∘ p)) (edges.filter fun e => !p e.1) := by
  let xs := vs.filter p
  let ys := vs.filter (not ∘ p)
  let left := edges.filter fun e => p e.1
  let right := edges.filter fun e => !p e.1
  have pv : (xs ++ ys).Perm vs := List.filter_append_perm p vs
  have pe : (left ++ right).Perm edges := List.filter_append_perm (fun e => p e.1) edges
  have validUnion (e : Edge) (he : e ∈ left ++ right) := valid e (pe.mem_iff.mp he)
  have split : graphComponentCount vs edges = graphComponentCount (xs ++ ys) (left ++ right) := by
    apply graphComponentCount_eq_of_projection _ _ _ _ nd (pv.nodup_iff.mpr nd)
      valid (fun e he => ⟨pv.mem_iff.mpr (validUnion e he).1, pv.mem_iff.mpr (validUnion e he).2⟩) id
    · exact fun _ hx => pv.mem_iff.mpr hx
    · exact fun y hy => ⟨y, pv.mem_iff.mp hy, rfl⟩
    · intro x _ y _ eq
      change x = y at eq
      subst y
      exact .refl _
    · exact fun _ he => .edge (pe.mem_iff.mpr he)
    · intro e he
      obtain ⟨hx, hy⟩ := validUnion e he
      exact ⟨e.1, hx, e.2, hy, rfl, rfl, .edge (pe.mem_iff.mp he)⟩
  rw [split]
  apply graphComponentCount_disjoint
  · intro x hx hy
    simpa [(List.mem_filter.mp hx).2] using (List.mem_filter.mp hy).2
  · intro e he
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    exact ⟨List.mem_filter.mpr ⟨(valid e he).1, h⟩,
      List.mem_filter.mpr ⟨(valid e he).2, side e he ▸ h⟩⟩
  · intro e he
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    exact ⟨List.mem_filter.mpr ⟨(valid e he).1, h⟩,
      List.mem_filter.mpr ⟨(valid e he).2, by simpa only [Function.comp_apply, ← side e he] using h⟩⟩

end Jones.ComponentGraph
