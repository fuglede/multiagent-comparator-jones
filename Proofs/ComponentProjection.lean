import Proofs.DirectedCutComponents

/-!
# Graph projections preserving the component count

A projection may contract connected fibers. If it maps edges to paths
and lifts target edges to paths, it induces a bijection of components.
-/

namespace Jones.ComponentGraph

open DirectedCutComponents

/-- A surjective projection between vertex lists that preserves and lifts
edges up to paths and has connected fibers. -/
structure Projection (source target : List Vertex) (old new : List Edge)
    (project : Vertex → Vertex) : Prop where
  map_vertex : ∀ x ∈ source, project x ∈ target
  lift_vertex : ∀ y ∈ target, ∃ x ∈ source, project x = y
  map_edge : ∀ e ∈ old, Connected new (project e.1) (project e.2)
  lift_edge : ∀ e ∈ new, ∃ x ∈ source, ∃ y ∈ source,
    project x = e.1 ∧ project y = e.2 ∧ Connected old x y
  connected_fiber : ∀ x ∈ source, ∀ y ∈ source, project x = project y → Connected old x y

theorem Projection.map_path {source target : List Vertex} {old new : List Edge}
    {project : Vertex → Vertex} (p : Projection source target old new project)
    {x y : Vertex} (h : Connected old x y) : Connected new (project x) (project y) := by
  induction h with
  | refl => exact .refl _
  | edge he => exact p.map_edge _ he
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem Projection.lift_path {source target : List Vertex} {old new : List Edge}
    {project : Vertex → Vertex} (p : Projection source target old new project)
    (valid : ∀ e ∈ new, e.1 ∈ target ∧ e.2 ∈ target) {a b : Vertex}
    (path : Connected new a b) :
    ∀ x ∈ source, ∀ y ∈ source, project x = a → project y = b → Connected old x y := by
  induction path with
  | refl =>
    intro x hx y hy eqX eqY
    exact p.connected_fiber x hx y hy (eqX.trans eqY.symm)
  | edge he =>
    intro x hx y hy eqX eqY
    obtain ⟨u, hu, v, hv, eqU, eqV, h⟩ := p.lift_edge _ he
    exact (p.connected_fiber x hx u hu (eqX.trans eqU.symm)).trans
      (h.trans (p.connected_fiber v hv y hy (eqV.trans eqY.symm)))
  | symm _ ih =>
    intro x hx y hy eqX eqY
    exact (ih y hy x hx eqY eqX).symm
  | @trans a mid b first second liftFirst liftSecond =>
    intro x hx y hy eqX eqY
    have midValid := (connected_vertices valid first).mp (eqX ▸ p.map_vertex x hx)
    obtain ⟨z, hz, eqZ⟩ := p.lift_vertex mid midValid
    exact (liftFirst x hx z hz eqX eqZ).trans (liftSecond z hz y hy eqZ eqY)

theorem Projection.connected_iff {source target : List Vertex} {old new : List Edge}
    {project : Vertex → Vertex} (p : Projection source target old new project)
    (valid : ∀ e ∈ new, e.1 ∈ target ∧ e.2 ∈ target)
    {x y : Vertex} (hx : x ∈ source) (hy : y ∈ source) :
    Connected old x y ↔ Connected new (project x) (project y) :=
  ⟨p.map_path, fun h => p.lift_path valid h x hx y hy rfl rfl⟩

private theorem blocks_length_le (left right : Components) (project : Vertex → Vertex)
    (nodup : left.flatten.Nodup) (nonempty : ∀ c ∈ left, c ≠ [])
    (rel : ∀ x ∈ left.flatten, ∀ y ∈ left.flatten,
      Together left x y ↔ Together right (project x) (project y)) :
    left.length ≤ right.length := by
  classical
  have found (c : List Vertex) (hc : c ∈ left) :
      ∃ d ∈ right, ∃ v, v ∈ c ∧ project v ∈ d := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (nonempty c hc)
    have mem := List.mem_flatten.mpr ⟨c, hc, hv⟩
    obtain ⟨d, hd, hx, _⟩ := (rel v mem v mem).mp ⟨c, hc, hv, hv⟩
    exact ⟨d, hd, v, hv, hx⟩
  let image (c : List Vertex) : List Vertex := if hc : c ∈ left then (found c hc).choose else []
  have image_mem {c : List Vertex} (hc : c ∈ left) :
      image c ∈ right ∧ ∃ v, v ∈ c ∧ project v ∈ image c := by
    simp only [image, dite_eq_left hc]
    exact (found c hc).choose_spec
  have injective {c d : List Vertex} (hc : c ∈ left) (hd : d ∈ left) (eq : image c = image d) :
      c = d := by
    obtain ⟨hi, x, hx, hix⟩ := image_mem hc
    obtain ⟨_, y, hy, hiy⟩ := image_mem hd
    have sx := List.mem_flatten.mpr ⟨c, hc, hx⟩
    have sy := List.mem_flatten.mpr ⟨d, hd, hy⟩
    obtain ⟨b, hb, hbx, hby⟩ := (rel x sx y sy).mpr ⟨image c, hi, hix, eq.symm ▸ hiy⟩
    exact (component_eq_of_mem _ nodup hc hb hx hbx).trans
      (component_eq_of_mem _ nodup hb hd hby hy)
  have noDup : (left.map image).Nodup := by
    apply List.pairwise_map.mpr
    exact (blocks_nodup left nodup nonempty).imp_of_mem
      (fun hx hy hne eq => hne (injective hx hy eq))
  have sub : left.map image ⊆ right := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (image_mem hc).1
  simpa only [List.length_map] using noDup.length_le_of_subset sub

/-- A component projection preserves the number computed by the defining fold. -/
theorem Projection.count_eq {source target : List Vertex} {old new : List Edge}
    {project : Vertex → Vertex} (p : Projection source target old new project)
    (ndOld : source.Nodup) (ndNew : target.Nodup)
    (vo : ∀ e ∈ old, e.1 ∈ source ∧ e.2 ∈ source)
    (vn : ∀ e ∈ new, e.1 ∈ target ∧ e.2 ∈ target) :
    graphComponentCount source old = graphComponentCount target new := by
  classical
  let left := old.foldl joinComponents (singletons source)
  let right := new.foldl joinComponents (singletons target)
  have pl : left.flatten.Perm source := fold_flatten_vertices source old
  have pr : right.flatten.Perm target := fold_flatten_vertices target new
  have rel (x : Vertex) (hx : x ∈ left.flatten) (y : Vertex) (hy : y ∈ left.flatten) :
      Together left x y ↔ Together right (project x) (project y) := by
    have ox := pl.mem_iff.mp hx
    have oy := pl.mem_iff.mp hy
    exact (together_fold_iff_connected old source ndOld vo ox).trans
      ((p.connected_iff vn ox oy).trans
        (together_fold_iff_connected new target ndNew vn (p.map_vertex x ox)).symm)
  let lift (y : Vertex) := if h : y ∈ target then (p.lift_vertex y h).choose else (0, 0)
  have lifted (y : Vertex) (hy : y ∈ right.flatten) :
      lift y ∈ left.flatten ∧ project (lift y) = y := by
    have ht := pr.mem_iff.mp hy
    simp only [lift, dite_eq_left ht]
    have h := (p.lift_vertex y ht).choose_spec
    exact ⟨pl.mem_iff.mpr h.1, h.2⟩
  have back (x : Vertex) (hx : x ∈ right.flatten) (y : Vertex) (hy : y ∈ right.flatten) :
      Together right x y ↔ Together left (lift x) (lift y) := by
    simpa only [(lifted x hx).2, (lifted y hy).2] using
      (rel (lift x) (lifted x hx).1 (lift y) (lifted y hy).1).symm
  exact Nat.le_antisymm
    (blocks_length_le left right project (pl.nodup_iff.mpr ndOld)
      (flat_fold_nonempty source old vo) rel)
    (blocks_length_le right left lift (pr.nodup_iff.mpr ndNew)
      (flat_fold_nonempty target new vn) back)

/-- Adding an isolated vertex adds one component. -/
theorem graphComponentCount_append_isolated (vertices : List Vertex) (edges : List Edge)
    (x : Vertex) (absent : x ∉ vertices) (valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices) :
    graphComponentCount (vertices ++ [x]) edges = graphComponentCount vertices edges + 1 := by
  have fold (cs : Components) :
      edges.foldl joinComponents (cs ++ [[x]]) = edges.foldl joinComponents cs ++ [[x]] := by
    induction edges generalizing cs with
    | nil => rfl
    | cons e rest ih =>
      have ep := valid e List.mem_cons_self
      have ne1 : e.1 ≠ x := fun h => absent (h ▸ ep.1)
      have ne2 : e.2 ≠ x := fun h => absent (h ▸ ep.2)
      have join : joinComponents (cs ++ [[x]]) e = joinComponents cs e ++ [[x]] := by
        simp [joinComponents, List.partition_eq_filter_filter, List.filter_append, ne1, ne2]
      rw [List.foldl_cons, List.foldl_cons, join, ih (fun f hf => valid f (List.mem_cons_of_mem _ hf))]
  simpa only [graphComponentCount, singletons, List.map_append, List.map_cons,
    List.map_nil, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using
    congrArg List.length (fold (singletons vertices))

end Jones.ComponentGraph
