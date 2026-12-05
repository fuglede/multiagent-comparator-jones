import Proofs.DirectedCutComponents

/-!
# Component counts under connected vertex identifications

A vertex projection can contract or subdivide paths without changing
the number of components. The criterion uses connected fibers and
lifting of target edges to paths in the source.
-/

namespace Jones.ComponentGraph

open DirectedCutComponents (graphComponentCount)

theorem Connected.map (f : Vertex → Vertex) (es fs : List Edge)
    (edges : ∀ e ∈ es, Connected fs (f e.1) (f e.2))
    {x y : Vertex} (h : Connected es x y) : Connected fs (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | edge he => exact edges _ he
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem partition_nodup (cs : Components) (nd : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ []) : cs.Nodup := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at nd
    refine List.nodup_cons.mpr ⟨?_, ih nd.2.1 (fun d hd => nonempty d (List.mem_cons_of_mem _ hd))⟩
    intro hc
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (nonempty c List.mem_cons_self)
    exact nd.2.2 x hx x (List.mem_flatten.mpr ⟨c, hc, hx⟩) rfl

private theorem length_le_of_map (xs ys : List Vertex) (es fs : List Edge)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (ex : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs) (ey : ∀ e ∈ fs, e.1 ∈ ys ∧ e.2 ∈ ys)
    (f : Vertex → Vertex) (maps : ∀ x ∈ xs, f x ∈ ys)
    (reflects : ∀ x ∈ xs, ∀ y ∈ xs, Connected fs (f x) (f y) → Connected es x y) :
    graphComponentCount xs es ≤ graphComponentCount ys fs := by
  classical
  let source := es.foldl joinComponents (singletons xs)
  let target := fs.foldl joinComponents (singletons ys)
  have vs : source.flatten.Perm xs := by simpa [source] using fold_flatten_perm es (singletons xs)
  have vt : target.flatten.Perm ys := by simpa [target] using fold_flatten_perm fs (singletons ys)
  have sn : source.flatten.Nodup := vs.nodup_iff.mpr nx
  have nonempty : ∀ c ∈ source, c ≠ [] :=
    fold_nonempty es (singletons xs) (by
      intro c hc
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
      simp) (fun e he => by simpa using (ex e he).1)
  have found (c : List Vertex) (hc : c ∈ source) :
      ∃ d ∈ target, ∃ x ∈ c, f x ∈ d := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (nonempty c hc)
    have mem : x ∈ xs := vs.mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hx⟩)
    obtain ⟨d, hd, hx'⟩ := List.mem_flatten.mp (vt.mem_iff.mpr (maps x mem))
    exact ⟨d, hd, x, hx, hx'⟩
  let image (c : List Vertex) : List Vertex :=
    if h : c ∈ source then (found c h).choose else []
  have image_mem {c : List Vertex} (hc : c ∈ source) :
      image c ∈ target ∧ ∃ x ∈ c, f x ∈ image c := by
    simp only [image, dite_eq_left hc]
    exact (found c hc).choose_spec
  have inj {c d : List Vertex} (hc : c ∈ source) (hd : d ∈ source)
      (eq : image c = image d) : c = d := by
    obtain ⟨hc', x, hx, hfx⟩ := image_mem hc
    obtain ⟨_, y, hy, hfy⟩ := image_mem hd
    have vx : x ∈ xs := vs.mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hx⟩)
    have vy : y ∈ xs := vs.mem_iff.mp (List.mem_flatten.mpr ⟨d, hd, hy⟩)
    have connected := (together_fold_iff_connected fs ys ny ey (maps x vx)).1
      ⟨image c, hc', hfx, eq.symm ▸ hfy⟩
    obtain ⟨a, ha, hxa, hya⟩ :=
      (together_fold_iff_connected es xs nx ex vx).2 (reflects x vx y vy connected)
    exact (component_eq_of_mem source sn hc ha hx hxa).trans
      (component_eq_of_mem source sn ha hd hya hy)
  have nd : (source.map image).Nodup := by
    apply List.pairwise_map.mpr
    exact (partition_nodup source sn nonempty).imp_of_mem
      (fun hc hd ne same => ne (inj hc hd same))
  have sub : source.map image ⊆ target := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact (image_mem hc).1
  simpa only [graphComponentCount, List.length_map] using nd.length_le_of_subset sub

/-- A surjective projection with connected fibers preserves the number of
components when source edges project to paths and target edges lift to paths. -/
theorem graphComponentCount_eq_of_projection (xs ys : List Vertex) (es fs : List Edge)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (ex : ∀ e ∈ es, e.1 ∈ xs ∧ e.2 ∈ xs) (ey : ∀ e ∈ fs, e.1 ∈ ys ∧ e.2 ∈ ys)
    (f : Vertex → Vertex) (maps : ∀ x ∈ xs, f x ∈ ys)
    (onto : ∀ y ∈ ys, ∃ x ∈ xs, f x = y)
    (fiber : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → Connected es x y)
    (edges : ∀ e ∈ es, Connected fs (f e.1) (f e.2))
    (lifts : ∀ e ∈ fs, ∃ x ∈ xs, ∃ y ∈ xs, f x = e.1 ∧ f y = e.2 ∧ Connected es x y) :
    graphComponentCount xs es = graphComponentCount ys fs := by
  classical
  let representative (y : Vertex) : Vertex := if h : y ∈ ys then (onto y h).choose else (0, 0)
  have preimage (y : Vertex) (hy : y ∈ ys) : representative y ∈ xs ∧ f (representative y) = y := by
    simp only [representative, dite_eq_left hy]
    exact (onto y hy).choose_spec
  have edgesBack (e : Edge) (he : e ∈ fs) : Connected es (representative e.1) (representative e.2) := by
    obtain ⟨x, hx, y, hy, eqx, eqy, path⟩ := lifts e he
    have ⟨s₁, eq₁⟩ := preimage _ (ey e he).1
    have ⟨s₂, eq₂⟩ := preimage _ (ey e he).2
    exact (fiber _ s₁ _ hx (eq₁.trans eqx.symm)).trans
      (path.trans (fiber _ hy _ s₂ (eqy.trans eq₂.symm)))
  apply Nat.le_antisymm
  · apply length_le_of_map xs ys es fs nx ny ex ey f maps
    intro x hx y hy path
    have ⟨sx, ex⟩ := preimage _ (maps x hx)
    have ⟨sy, ey⟩ := preimage _ (maps y hy)
    exact (fiber x hx _ sx ex.symm).trans
      ((path.map representative fs es edgesBack).trans (fiber _ sy y hy ey))
  · apply length_le_of_map ys xs fs es ny nx ey ex representative (fun y hy => (preimage y hy).1)
    intro x hx y hy path
    simpa only [(preimage x hx).2, (preimage y hy).2] using path.map f es fs edges

end Jones.ComponentGraph
