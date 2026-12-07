import Proofs.DirectedCutComponents
import Proofs.ResolutionComponents
import Proofs.GraphComponentProjection
import Init.Data.List.Nat.Range
import Init.Data.List.Nat.TakeDrop

/-!
# Components of a braid closure and cycles of its strand permutation
-/

namespace Jones.ClosurePermutation

open ComponentGraph

/-- Swap the columns on the two sides of the gap `i`. -/
def swap (i x : Nat) : Nat :=
  if x = i then i + 1 else if x = i + 1 then i else x

/-- Swapping adjacent columns twice fixes every column. -/
theorem swap_involutive (i x : Nat) : swap i (swap i x) = x := by
  by_cases h : x = i
  · subst x
    simp [swap]
  · by_cases h' : x = i + 1 <;> simp [swap, h, h']

private theorem swap_valid (i : Fin n) (x : Nat) (hx : x < n + 1) :
    swap i.val x < n + 1 := by
  have hi := i.isLt
  simp only [swap]
  split <;> first | omega | (split <;> omega)

/-- Follow a strand through the crossing indices in row order. -/
def follow (indices : List (Fin n)) (x : Nat) : Nat :=
  indices.foldl (fun c i => swap i.val c) x

/-- A strand in the braid remains within its range of columns. -/
theorem follow_valid (indices : List (Fin n)) (x : Nat) (hx : x < n + 1) :
    follow indices x < n + 1 := by
  induction indices generalizing x with
  | nil => exact hx
  | cons i indices ih => exact ih _ (swap_valid i x hx)

/-- Reading the transpositions in reverse undoes the strand permutation. -/
theorem follow_reverse (indices : List (Fin n)) (x : Nat) :
    follow indices.reverse (follow indices x) = x := by
  induction indices generalizing x with
  | nil => rfl
  | cons i indices ih =>
    simp only [follow, List.reverse_cons, List.foldl_cons, List.foldl_append]
    change swap i.val (follow indices.reverse (follow indices (swap i.val x))) = x
    rw [ih, swap_involutive]

/-- The product of the adjacent transpositions underlying a braid word. -/
def strandPermutation (w : BraidWord n) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨follow (w.map Crossing.index) i.val, follow_valid _ _ i.isLt⟩

theorem strandPermutation_bijective (w : BraidWord n) :
    Function.Injective (strandPermutation w) ∧ Function.Surjective (strandPermutation w) := by
  let inverse (i : Fin (n + 1)) : Fin (n + 1) :=
    ⟨follow (w.map Crossing.index).reverse i.val, follow_valid _ _ i.isLt⟩
  have left (i) : inverse (strandPermutation w i) = i := Fin.ext (follow_reverse _ _)
  have right (i) : strandPermutation w (inverse i) = i := by
    apply Fin.ext
    simpa [strandPermutation, inverse] using follow_reverse (w.map Crossing.index).reverse i.val
  exact ⟨fun _ _ h => (left _).symm.trans ((congrArg inverse h).trans (left _)),
    fun i => ⟨inverse i, right i⟩⟩

private theorem rowEdges_crossed (row : Nat) (i : Fin n) (e : Edge) :
    e ∈ rowEdges row i .crossed ↔
      ∃ x < n + 1, e = ((row, x),(row + 1, swap i.val x)) := by
  have hi := i.isLt
  simp only [rowEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ((rfl | rfl) | ⟨j, ⟨h, h₁, h₂⟩, rfl⟩)
    · exact ⟨i.val, by omega, by simp [swap]⟩
    · exact ⟨i.val + 1, by omega, by simp [swap]⟩
    · exact ⟨j, h, by simp [swap, h₁, h₂]⟩
  · rintro ⟨x, h, rfl⟩
    by_cases h₁ : x = i.val
    · exact .inl (.inl (by simp [swap, h₁]))
    · by_cases h₂ : x = i.val + 1
      · exact .inl (.inr (by simp [swap, h₂]))
      · exact .inr ⟨x, ⟨h, h₁, h₂⟩, by simp [swap, h₁, h₂]⟩

private def grid (height width : Nat) : List Vertex :=
  (List.range height).flatMap fun row => (List.range width).map (row, ·)

private theorem mem_grid {v : Vertex} {height width : Nat} :
    v ∈ grid height width ↔ v.1 < height ∧ v.2 < width := by
  rcases v with ⟨r, x⟩
  simp [grid, List.mem_flatMap, List.mem_map]

private theorem grid_nodup (height width : Nat) : (grid height width).Nodup := by
  rw [grid, List.flatMap_def, List.Nodup, List.pairwise_flatten, List.pairwise_map]
  constructor
  · intro l hl
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hl
    rw [List.pairwise_map]
    exact (List.nodup_range (n := width)).imp (fun h hn => h (congrArg Prod.snd hn))
  · apply (List.nodup_range (n := height)).imp
    intro a b hab x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact fun h => hab (congrArg Prod.fst h)

private def openEdges (indices : List (Fin n)) : List Edge :=
  indices.zipIdx.flatMap fun (i, row) => rowEdges row i .crossed

private def closureEdges (n length : Nat) : List Edge :=
  (List.range (n + 1)).map fun j => ((length, j),(0, j))

private def graphEdges (indices : List (Fin n)) : List Edge :=
  openEdges indices ++ closureEdges n indices.length

private theorem openEdge_spec (indices : List (Fin n)) (e : Edge) :
    e ∈ openEdges indices ↔ ∃ (r : Nat) (hr : r < indices.length) (x : Nat),
      x < n + 1 ∧ e = ((r, x),(r + 1, swap indices[r].val x)) := by
  constructor
  · intro h
    obtain ⟨⟨i, r⟩, hm, he⟩ := List.mem_flatMap.mp h
    obtain ⟨x, hx, rfl⟩ := (rowEdges_crossed r i e).mp he
    have hg := List.mk_mem_zipIdx_iff_getElem?.mp hm
    obtain ⟨hr, hi⟩ := List.getElem?_eq_some_iff.mp hg
    exact ⟨r, hr, x, hx, by rw [hi]⟩
  · rintro ⟨r, hr, x, hx, rfl⟩
    refine List.mem_flatMap.mpr ⟨(indices[r], r), ?_, ?_⟩
    · exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hr, rfl⟩)
    · exact (rowEdges_crossed _ _ _).mpr ⟨x, hx, rfl⟩

private theorem graphEdge_valid (indices : List (Fin n)) (e : Edge) (he : e ∈ graphEdges indices) :
    e.1 ∈ grid (indices.length + 1) (n + 1) ∧ e.2 ∈ grid (indices.length + 1) (n + 1) := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨r, hr, x, hx, rfl⟩ := (openEdge_spec indices e).mp he
    exact ⟨mem_grid.mpr ⟨by dsimp; omega, hx⟩, mem_grid.mpr ⟨by dsimp; omega, swap_valid _ _ hx⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    replace hj := List.mem_range.mp hj
    exact ⟨mem_grid.mpr ⟨by dsimp; omega, hj⟩, mem_grid.mpr ⟨by dsimp; omega, hj⟩⟩

private def bottom (indices : List (Fin n)) (v : Vertex) : Nat :=
  follow (indices.drop v.1) v.2

private theorem bottom_at_ends (indices : List (Fin n)) (x : Nat) :
    bottom indices (indices.length, x) = x ∧ bottom indices (0, x) = follow indices x := by
  simp [bottom, follow]

private theorem bottom_step (indices : List (Fin n)) (r : Nat) (hr : r < indices.length) (x : Nat) :
    bottom indices (r, x) = bottom indices (r + 1, swap indices[r].val x) := by
  dsimp only [bottom]
  rw [List.drop_eq_getElem_cons hr]
  rfl

private theorem vertex_to_bottom (indices : List (Fin n)) (r x : Nat)
    (hr : r ≤ indices.length) (hx : x < n + 1) :
    Connected (graphEdges indices) (r, x) (indices.length, bottom indices (r, x)) := by
  have aux (k : Nat) (r x : Nat) (h : r + k = indices.length) (hx : x < n + 1) :
      Connected (graphEdges indices) (r, x) (indices.length, bottom indices (r, x)) := by
    induction k generalizing r x with
    | zero =>
      have hr : r = indices.length := by omega
      subst r
      rw [(bottom_at_ends indices x).1]
      exact .refl _
    | succ k ih =>
      have hr : r < indices.length := by omega
      let x' := swap indices[r].val x
      have step : Connected (graphEdges indices) (r, x) (r + 1, x') := .edge
        (List.mem_append_left _ ((openEdge_spec _ _).mpr ⟨r, hr, x, hx, rfl⟩))
      rw [bottom_step indices r hr x]
      exact step.trans (ih (r + 1) x' (by omega) (swap_valid _ _ hx))
  exact aux (indices.length - r) r x (by omega) hx

private def cycleEdges (indices : List (Fin n)) : List Edge :=
  (List.range (n + 1)).map fun x => ((0, x),(0, follow indices x))

/-- The components of the permutation graph are its cycles. -/
def SameCycle (indices : List (Fin n)) (x y : Nat) : Prop :=
  Connected (cycleEdges indices) (0, x) (0, y)

theorem sameCycle_follow (indices : List (Fin n)) {x : Nat} (hx : x < n+1) :
    SameCycle indices x (follow indices x) :=
  Connected.edge (List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩)

/-- A predicate preserved by the strand permutation is constant on each cycle. -/
theorem SameCycle.invariant {indices : List (Fin n)} {x y : Nat} {p : Nat → Prop}
    (h : SameCycle indices x y) (step : ∀ a, p (follow indices a) ↔ p a) : p x ↔ p y := by
  have preserve {a b : Vertex} (h : Connected (cycleEdges indices) a b) : p a.2 ↔ p b.2 := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
    | edge hv =>
      obtain ⟨v, _, eq⟩ := List.mem_map.mp hv
      cases eq
      exact (step v).symm
  exact preserve h

private theorem connected_projects (indices : List (Fin n)) {v w : Vertex}
    (h : Connected (graphEdges indices) v w) : SameCycle indices (bottom indices v) (bottom indices w) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @edge v w h =>
    rcases List.mem_append.mp h with he | he
    · obtain ⟨r, hr, x, _, hv⟩ := (openEdge_spec _ _).mp he
      simp only [Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      rw [bottom_step indices r hr x]
      exact .refl _
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp he
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      rw [(bottom_at_ends indices x).1, (bottom_at_ends indices x).2]
      exact .edge (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem cycle_lifts (indices : List (Fin n)) {x y : Nat}
    (h : SameCycle indices x y) :
    Connected (graphEdges indices) (indices.length, x) (indices.length, y) := by
  change Connected (cycleEdges indices) (0, x) (0, y) at h
  have aux : ∀ {v w : Vertex}, Connected (cycleEdges indices) v w →
      Connected (graphEdges indices) (indices.length, v.2) (indices.length, w.2) := by
    intro v w h
    induction h with
    | refl => exact .refl _
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | @edge v w h =>
      obtain ⟨x, hx, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      have close : Connected (graphEdges indices) (indices.length, x) (0, x) :=
        .edge (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
      have tail := vertex_to_bottom indices 0 x (by omega) (List.mem_range.mp hx)
      rw [(bottom_at_ends indices x).2] at tail
      exact close.trans tail
  exact aux h

private def vertices (indices : List (Fin n)) : List Vertex :=
  grid (indices.length + 1) (n + 1)

private def components (indices : List (Fin n)) : Components :=
  (graphEdges indices).foldl joinComponents (singletons (vertices indices))

private theorem vertices_perm (indices : List (Fin n)) :
    (components indices).flatten.Perm (vertices indices) := by
  simpa only [components, flatten_singletons] using fold_flatten_perm (graphEdges indices) (singletons (vertices indices))

private theorem components_nodup (indices : List (Fin n)) : (components indices).flatten.Nodup :=
  (vertices_perm indices).nodup_iff.mpr (grid_nodup _ _)

private theorem component_to_bottom (indices : List (Fin n)) {c : List Vertex}
    (hc : c ∈ components indices) : ∃ x, (indices.length, x) ∈ c := by
  have hn : c ≠ [] :=
    fold_nonempty (graphEdges indices) (singletons (vertices indices)) (by
      intro d hd
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hd
      simp) (by
      intro e he
      rw [flatten_singletons]
      exact (graphEdge_valid indices e he).1) c hc
  obtain ⟨⟨r, x⟩, hv⟩ := List.exists_mem_of_ne_nil c hn
  have hrect := (vertices_perm indices).mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hv⟩)
  have ⟨hr, hx⟩ := mem_grid.mp hrect
  have hreach := vertex_to_bottom indices r x (by omega) hx
  obtain ⟨d, hd, hv', hb⟩ :=
    (together_fold_iff_connected (graphEdges indices) (vertices indices) (grid_nodup _ _)
      (graphEdge_valid indices) hrect).mpr hreach
  cases component_eq_of_mem _ (components_nodup indices) hc hd hv hv'
  exact ⟨_, hb⟩

private theorem component_bottom_bounds (indices : List (Fin n)) {c : List Vertex}
    (hc : c ∈ components indices) {x : Nat} (hx : (indices.length, x) ∈ c) : x < n + 1 :=
  (mem_grid.mp ((vertices_perm indices).mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hx⟩))).2

private theorem together_iff_cycle (indices : List (Fin n)) {x y : Nat} (hx : x < n + 1) :
    Together (components indices) (indices.length, x) (indices.length, y) ↔ SameCycle indices x y := by
  have h := together_fold_iff_connected (graphEdges indices) (vertices indices) (grid_nodup _ _)
    (graphEdge_valid indices) (y := (indices.length, y)) (mem_grid.mpr ⟨by dsimp; omega, hx⟩ :
      (indices.length, x) ∈ vertices indices)
  constructor
  · intro ht
    have hc := connected_projects indices (h.mp ht)
    rwa [(bottom_at_ends indices x).1, (bottom_at_ends indices y).1] at hc
  · intro hy
    exact h.mpr (cycle_lifts indices hy)

private def bottomColumns (length : Nat) (c : List Vertex) : List Nat :=
  c.filterMap fun v => if v.1 = length then some v.2 else none

private theorem mem_bottomColumns (length : Nat) (c : List Vertex) (x : Nat) :
    x ∈ bottomColumns length c ↔ (length, x) ∈ c := by
  constructor
  · intro h
    obtain ⟨⟨r, j⟩, hm, hx⟩ := List.mem_filterMap.mp h
    by_cases hr : r = length
    · simp [hr] at hx
      simpa [hr, hx] using hm
    · simp [hr] at hx
  · intro h
    exact List.mem_filterMap.mpr ⟨(length, x), h, by simp⟩

private def representative (indices : List (Fin n)) (c : List Vertex) : Nat :=
  ((bottomColumns indices.length c).min?).getD 0

private theorem representative_spec (indices : List (Fin n)) {c : List Vertex}
    (hc : c ∈ components indices) :
    (indices.length, representative indices c) ∈ c ∧
      ∀ x, (indices.length, x) ∈ c → representative indices c ≤ x := by
  obtain ⟨x, hx⟩ := component_to_bottom indices hc
  have hn : bottomColumns indices.length c ≠ [] := by
    intro he
    have h := (mem_bottomColumns _ _ _).mpr hx
    rw [he] at h
    exact List.not_mem_nil h
  have hmin := List.min?_eq_some_min hn
  have ⟨hmem, hle⟩ := List.min?_eq_some_iff.mp hmin
  simp only [representative, hmin, Option.getD_some]
  exact ⟨(mem_bottomColumns _ _ _).mp hmem, fun j hj => hle j ((mem_bottomColumns _ _ _).mpr hj)⟩

private def IsCycleMinimum (indices : List (Fin n)) (x : Nat) : Prop :=
  ∀ y < n + 1, SameCycle indices x y → x ≤ y

private def cycleComponents (indices : List (Fin n)) : Components :=
  (cycleEdges indices).foldl joinComponents (singletons (grid 1 (n + 1)))

private def sharesCycle (indices : List (Fin n)) (x y : Nat) : Bool :=
  (cycleComponents indices).any fun c => c.contains (0, x) && c.contains (0, y)

private theorem sharesCycle_spec (indices : List (Fin n)) {x y : Nat} (hx : x < n + 1) :
    sharesCycle indices x y = true ↔ SameCycle indices x y := by
  have valid (e : Edge) (he : e ∈ cycleEdges indices) :
      e.1 ∈ grid 1 (n + 1) ∧ e.2 ∈ grid 1 (n + 1) := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hj := List.mem_range.mp hj
    exact ⟨mem_grid.mpr ⟨by dsimp; decide, hj⟩, mem_grid.mpr ⟨by dsimp; decide, follow_valid _ _ hj⟩⟩
  have h : Together (cycleComponents indices) (0, x) (0, y) ↔ SameCycle indices x y :=
    together_fold_iff_connected _ _ (grid_nodup _ _) valid (mem_grid.mpr ⟨by dsimp; decide, hx⟩)
  simpa [sharesCycle, Together, List.any_eq_true] using h

/-- The list of least column numbers of the permutation cycles. -/
def cycleRepresentatives (indices : List (Fin n)) : List Nat :=
  (List.range (n + 1)).filter fun x =>
    (List.range x).all fun y => !sharesCycle indices x y

/-- Count the cycles by their least columns. -/
def cycleCount (indices : List (Fin n)) : Nat :=
  (cycleRepresentatives indices).length

@[simp] theorem cycleCount_cancel (i : Fin n) (indices : List (Fin n)) :
    cycleCount (i :: i :: indices) = cycleCount indices := by
  have edges : cycleEdges (i :: i :: indices) = cycleEdges indices := by
    unfold cycleEdges
    apply List.map_congr_left
    intro x _
    change ((0,x),(0, follow indices (swap i.val (swap i.val x)))) = ((0,x),(0,follow indices x))
    rw [swap_involutive]
  simp only [cycleCount, cycleRepresentatives, sharesCycle, cycleComponents, edges]

private theorem mem_cycleRepresentatives (indices : List (Fin n)) (x : Nat) :
    x ∈ cycleRepresentatives indices ↔ x < n + 1 ∧ IsCycleMinimum indices x := by
  simp only [cycleRepresentatives, List.mem_filter, List.mem_range, List.all_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y _ hcyc => Nat.le_of_not_gt (fun hy => ?_)⟩
    exact (Eq.mpr (Bool.not_eq_true _) (h y hy)) ((sharesCycle_spec indices hx).mpr hcyc)
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => Eq.mp (Bool.not_eq_true _) (fun hcyc => ?_)⟩
    exact (Nat.not_le_of_lt hy) (h y (by omega) ((sharesCycle_spec indices hx).mp hcyc))

private theorem representative_is_minimum (indices : List (Fin n)) {c : List Vertex}
    (hc : c ∈ components indices) : representative indices c ∈ cycleRepresentatives indices := by
  have ⟨hrep, hl⟩ := representative_spec indices hc
  have valid := component_bottom_bounds indices hc hrep
  refine (mem_cycleRepresentatives _ _).mpr ⟨valid, ?_⟩
  intro y _ hcycle
  obtain ⟨d, hd, hm, hy⟩ := (together_iff_cycle indices valid).mpr hcycle
  cases component_eq_of_mem _ (components_nodup indices) hc hd hrep hm
  exact hl _ hy

private theorem bottom_component (indices : List (Fin n)) {x : Nat} (hx : x < n + 1) :
    ∃ c ∈ components indices, (indices.length, x) ∈ c :=
  List.mem_flatten.mp ((vertices_perm indices).mem_iff.mpr (mem_grid.mpr ⟨by dsimp; omega, hx⟩))

private theorem representative_cycle (indices : List (Fin n)) {c : List Vertex} {x : Nat}
    (hc : c ∈ components indices) (hx : (indices.length, x) ∈ c) :
    SameCycle indices x (representative indices c) := by
  exact (together_iff_cycle indices (component_bottom_bounds indices hc hx)).mp
    ⟨c, hc, hx,(representative_spec indices hc).1⟩

private theorem cycleRepresentatives_spec (indices : List (Fin n)) (x : Nat) :
    x ∈ cycleRepresentatives indices ↔ x ∈ (components indices).map (representative indices) := by
  constructor
  · intro h
    obtain ⟨hx, hm⟩ := (mem_cycleRepresentatives _ _).mp h
    obtain ⟨c, hc, hxc⟩ := bottom_component indices hx
    obtain ⟨hr, hle⟩ := representative_spec indices hc
    have h₂ := hm _ (component_bottom_bounds indices hc hr) (representative_cycle indices hc hxc)
    exact List.mem_map.mpr ⟨c, hc, Nat.le_antisymm (hle x hxc) h₂⟩
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact representative_is_minimum indices hc

private theorem component_representatives_nodup (indices : List (Fin n)) :
    ((components indices).map (representative indices)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply (List.pairwise_flatten.mp (components_nodup indices)).2.imp_of_mem
  intro c d hc hd disjoint h
  exact disjoint _ (representative_spec indices hc).1
    _ (representative_spec indices hd).1 (congrArg (indices.length, ·) h)

private theorem representatives_nodup (indices : List (Fin n)) :
    (cycleRepresentatives indices).Nodup :=
  (List.nodup_range (n := n + 1)).filter _

private theorem components_length_eq_cycleCount (indices : List (Fin n)) :
    (components indices).length = cycleCount indices := by
  unfold cycleCount
  rw [← List.length_map (f := representative indices) (as := components indices)]
  apply Nat.le_antisymm
  · exact (component_representatives_nodup indices).length_le_of_subset
      (fun _ hx => (cycleRepresentatives_spec indices _).mpr hx)
  · exact (representatives_nodup indices).length_le_of_subset
      (fun _ hx => (cycleRepresentatives_spec indices _).mp hx)

private theorem componentCount_eq_components (indices : List (Fin n)) :
    componentCount (indices.map fun i => (i, Routing.crossed)) = (components indices).length := by
  simp only [componentCount, List.length_map, List.zipIdx_map, List.flatMap_map, Function.comp_def,
    components, graphEdges, openEdges, closureEdges, singletons, vertices, grid, List.map_flatMap, List.map_map]
  rfl

/-- Every cycle of the adjacent-transposition product contributes one circle
to the braid closure. The word is processed in row order. -/
theorem componentCount_eq_cycleCount (w : BraidWord n) :
    componentCount (w.map fun c => (c.index, Routing.crossed)) =
      cycleCount (w.map Crossing.index) := by
  rw [← components_length_eq_cycleCount, ← componentCount_eq_components, List.map_map]
  rfl

private theorem exists_minimum_in_cycle (indices : List (Fin n)) {x : Nat} (hx : x < n + 1) :
    ∃ y ∈ cycleRepresentatives indices, SameCycle indices x y := by
  obtain ⟨c, hc, hm⟩ := bottom_component indices hx
  exact ⟨representative indices c, representative_is_minimum indices hc, representative_cycle indices hc hm⟩

theorem cycleCount_one_iff (indices : List (Fin n)) :
    cycleCount indices = 1 ↔ ∀ (x y : Fin (n + 1)), SameCycle indices x.val y.val := by
  constructor
  · intro h x y
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h
    obtain ⟨a, ha, hxa⟩ := exists_minimum_in_cycle indices x.isLt
    obtain ⟨b, hb, hyb⟩ := exists_minimum_in_cycle indices y.isLt
    rw [hz] at ha hb
    have hab := (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
    subst b
    exact hxa.trans hyb.symm
  · intro h
    obtain ⟨z, hz, _⟩ := exists_minimum_in_cycle indices (x := 0) (by omega)
    have hsingle : cycleRepresentatives indices ⊆ [z] := by
      intro a ha
      obtain ⟨ha', hma⟩ := (mem_cycleRepresentatives _ _).mp ha
      obtain ⟨hz', hmz⟩ := (mem_cycleRepresentatives _ _).mp hz
      have hcyc := h ⟨a, ha'⟩ ⟨z, hz'⟩
      exact List.mem_singleton.mpr (Nat.le_antisymm (hma _ hz' hcyc) (hmz _ ha' hcyc.symm))
    exact Nat.le_antisymm ((representatives_nodup indices).length_le_of_subset hsingle)
      (List.length_pos_of_mem hz)

/-- A closed braid is a knot exactly when its permutation is a single cycle. -/
theorem isKnot_iff_singleCycle (b : Braid) :
    IsKnot b ↔ ∀ (x y : Fin (b.gaps + 1)),
      SameCycle (b.word.map Crossing.index) x.val y.val := by
  rw [IsKnot, componentCount_eq_cycleCount, cycleCount_one_iff]

private theorem sameCycle_nil_eq {x y : Nat} (h : SameCycle ([] : List (Fin n)) x y) : x = y := by
  have aux {a b : Vertex} (h : Connected (cycleEdges ([] : List (Fin n))) a b) : a = b := by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
    | edge h =>
      obtain ⟨i, _, h⟩ := List.mem_map.mp h
      exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
  exact congrArg Prod.snd (aux h)

@[simp] theorem cycleCount_nil (n : Nat) : cycleCount ([] : List (Fin n)) = n + 1 := by
  unfold cycleCount cycleRepresentatives
  rw [List.filter_eq_self.mpr]
  · simp
  · intro x hx
    have hm : x ∈ cycleRepresentatives ([] : List (Fin n)) :=
      (mem_cycleRepresentatives _ _).mpr
        ⟨List.mem_range.mp hx, fun _ _ h => Nat.le_of_eq (sameCycle_nil_eq h)⟩
    exact (List.mem_filter.mp hm).2

theorem one_strand_isKnot (w : BraidWord 0) : IsKnot ⟨0, w⟩ := by
  apply (isKnot_iff_singleCycle _).mpr
  intro x y
  have he : x = y := by
    apply Fin.ext
    have hx : x.val < 1 := x.isLt
    have hy : y.val < 1 := y.isLt
    omega
  subst y
  exact .refl _

open DirectedCutComponents ResolutionComponents

private def cycleSuccessor (indices : List (Fin n)) (v : Vertex) : Vertex :=
  (0, follow indices v.2)

private theorem cycleVertices_map (indices : List (Fin n)) :
    ((closedVertices n 0).map (cycleSuccessor indices)).Perm (closedVertices n 0) := by
  apply (List.perm_ext_iff_of_nodup _ (closedVertices_nodup _ _)).mpr
  · intro v
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have hcol := (mem_closedVertices.mp hx).2
      exact mem_closedVertices.mpr ⟨Nat.le_refl _, by
        have := follow_valid indices x.2 (by omega)
        simpa [cycleSuccessor] using Nat.lt_succ_iff.mp this⟩
    · intro h
      obtain ⟨r, c⟩ := v
      obtain ⟨hr, hc⟩ := mem_closedVertices.mp h
      change r ≤ 0 at hr
      have hr' : r = 0 := by omega
      subst r
      refine List.mem_map.mpr ⟨(0, follow indices.reverse c),
        mem_closedVertices.mpr ⟨Nat.le_refl _, ?_⟩, ?_⟩
      · exact Nat.lt_succ_iff.mp (follow_valid _ _ (by simpa using Nat.lt_succ_of_le hc))
      · simpa [cycleSuccessor] using
          congrArg (fun x : Nat => ((0 : Nat), x)) (follow_reverse indices.reverse c)
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (l := closedVertices n 0) ?_ (closedVertices_nodup n 0)
    intro x y hx hy ne eq
    have hc := congrArg (fun v : Vertex => follow indices.reverse v.2) eq
    simp only [cycleSuccessor, follow_reverse] at hc
    have hrx := (mem_closedVertices.mp hx).1
    have hry := (mem_closedVertices.mp hy).1
    exact ne (Prod.ext (by omega) hc)

private theorem cycleEdges_eq (indices : List (Fin n)) :
    cycleEdges indices = (closedVertices n 0).map (fun v => (v, cycleSuccessor indices v)) := by
  simp [cycleEdges, cycleSuccessor, closedVertices]

private theorem cycleEdges_valid (indices : List (Fin n)) :
    ∀ e ∈ cycleEdges indices, e.1 ∈ closedVertices n 0 ∧ e.2 ∈ closedVertices n 0 := by
  rw [cycleEdges_eq]
  intro e h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨hx, (cycleVertices_map indices).mem_iff.mp (List.mem_map_of_mem hx)⟩

private theorem cycleGraphCount_cons (i : Fin n) (indices : List (Fin n)) :
    let count := graphComponentCount (closedVertices n 0)
    count (cycleEdges (i :: indices)) + 1 = count (cycleEdges indices) ∨
      count (cycleEdges indices) + 1 = count (cycleEdges (i :: indices)) := by
  let vs := closedVertices n 0
  let a : Vertex := (0, i.val)
  let b : Vertex := (0, i.val + 1)
  let f := cycleSuccessor indices
  let g := cycleSuccessor (i :: indices)
  have ha : a ∈ vs := mem_closedVertices.mpr ⟨Nat.le_refl _, Nat.le_of_lt i.isLt⟩
  have hb : b ∈ vs := mem_closedVertices.mpr ⟨Nat.le_refl _, i.isLt⟩
  have ne : a ≠ b := by simp [a, b]
  have nodup := closedVertices_nodup n 0
  have hOld := restore_edges_perm vs f f a b nodup ha hb ne (by intros; rfl)
  have agree (x : Vertex) (hx : x ∈ vs) (h1 : x ≠ a) (h2 : x ≠ b) : f x = g x := by
    have hrow := (mem_closedVertices.mp hx).1
    have hr : x.1 = 0 := by omega
    have hxa : x.2 ≠ i.val := fun h => h1 (Prod.ext hr h)
    have hxb : x.2 ≠ i.val + 1 := fun h => h2 (Prod.ext hr h)
    simp [f, g, cycleSuccessor, follow, swap, hxa, hxb]
  have hGA : g a = f b := by simp [g, a, f, b, cycleSuccessor, follow, swap]
  have hGB : g b = f a := by simp [g, b, f, a, cycleSuccessor, follow, swap]
  have hNew := restore_edges_perm vs f g a b nodup ha hb ne agree
  rw [hGA, hGB] at hNew
  rw [← cycleEdges_eq] at hOld hNew
  have hCountOld := graphComponentCount_perm vs nodup (cycleEdges_valid indices) hOld.symm
  have hCountNew := graphComponentCount_perm vs nodup (cycleEdges_valid (i :: indices)) hNew.symm
  dsimp only
  change graphComponentCount vs (cycleEdges (i :: indices)) + 1 =
      graphComponentCount vs (cycleEdges indices) ∨
    graphComponentCount vs (cycleEdges indices) + 1 =
      graphComponentCount vs (cycleEdges (i :: indices))
  rw [hCountOld, hCountNew]
  exact (swap_componentCount vs f a b nodup (cycleVertices_map indices) ha hb ne).symm

private theorem cycleCount_eq_cycleGraphCount (indices : List (Fin n)) :
    cycleCount indices = graphComponentCount (closedVertices n 0) (cycleEdges indices) := by
  rw [← components_length_eq_cycleCount]
  change graphComponentCount (vertices indices) (graphEdges indices) = _
  let project (v : Vertex) : Vertex := (0,bottom indices v)
  refine graphComponentCount_eq_of_projection _ _ _ _ (grid_nodup _ _) (closedVertices_nodup _ _)
    (graphEdge_valid indices) (cycleEdges_valid indices) project ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have col := (mem_grid.mp hv).2
    exact mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ (follow_valid _ _ col)⟩
  · rintro ⟨r,c⟩ hv
    obtain ⟨row,col⟩ := mem_closedVertices.mp hv
    have zero : r = 0 := by omega
    subst r
    exact ⟨(indices.length,c),mem_grid.mpr ⟨by dsimp; omega,by omega⟩,by
      simp [project,(bottom_at_ends indices c).1]⟩
  · rintro ⟨r,c⟩ hx ⟨s,d⟩ hy same
    have eq := congrArg Prod.snd same
    have ⟨hr,hc⟩ := mem_grid.mp hx
    have ⟨hs,hd⟩ := mem_grid.mp hy
    have x := vertex_to_bottom indices r c (by omega) hc
    have y := vertex_to_bottom indices s d (by omega) hd
    change bottom indices (r,c) = bottom indices (s,d) at eq
    rw [eq] at x
    exact x.trans y.symm
  · intro e he
    exact connected_projects indices (.edge he)
  · intro e he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have col := List.mem_range.mp hc
    refine ⟨(indices.length,c),mem_grid.mpr ⟨by dsimp; omega,col⟩,
      (indices.length,follow indices c),mem_grid.mpr ⟨by dsimp; omega,follow_valid _ _ col⟩,
      by simp [project,(bottom_at_ends indices c).1],
      by simp [project,(bottom_at_ends indices (follow indices c)).1],?_⟩
    exact cycle_lifts indices (Connected.edge (List.mem_map.mpr ⟨c,hc,rfl⟩))

/-- Count cycles with one component join per edge of the strand permutation. -/
def cycleCountByUnion (indices : List (Fin n)) : Nat :=
  graphComponentCount (closedVertices n 0) (cycleEdges indices)

theorem cycleCountByUnion_eq (indices : List (Fin n)) : cycleCountByUnion indices = cycleCount indices :=
  (cycleCount_eq_cycleGraphCount indices).symm

/-- Inserting an initial transposition changes the cycle count by one. -/
theorem cycleCount_cons_changes_one (i : Fin n) (indices : List (Fin n)) :
    cycleCount (i :: indices) + 1 = cycleCount indices ∨
      cycleCount indices + 1 = cycleCount (i :: indices) := by
  rw [cycleCount_eq_cycleGraphCount,cycleCount_eq_cycleGraphCount]
  exact cycleGraphCount_cons i indices

/-- Equal permutations have equal cycle counts. -/
theorem cycleCount_eq_of_follow_eq {u v : List (Fin n)} (same : ∀ c, follow u c = follow v c) :
    cycleCount u = cycleCount v := by
  rw [cycleCount_eq_cycleGraphCount,cycleCount_eq_cycleGraphCount]
  simp only [cycleEdges,same]

theorem cycleCount_positive (indices : List (Fin n)) : 0 < cycleCount indices := by
  obtain ⟨_,mem,_⟩ := exists_minimum_in_cycle indices (x := 0) (by omega)
  exact List.length_pos_of_mem mem

private theorem cycleGraphCount_parity (indices : List (Fin n)) :
    graphComponentCount (closedVertices n 0) (cycleEdges indices) % 2 =
      (n + 1 + indices.length) % 2 := by
  induction indices with
  | nil =>
    have h := graphComponentCount_congr (closedVertices n 0) (cycleEdges ([] : List (Fin n))) []
        (closedVertices_nodup _ _) (cycleEdges_valid _) (by simp) (by
          intro x y
          constructor
          · intro path
            induction path with
            | refl => exact .refl _
            | symm _ ih => exact ih.symm
            | trans _ _ ih ih' => exact ih.trans ih'
            | @edge a b h =>
              obtain ⟨_, _, eq⟩ := List.mem_map.mp h
              have he : a = b := (congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq)
              subst b
              exact .refl _
          · intro path
            induction path with
            | refl => exact .refl _
            | symm _ ih => exact ih.symm
            | trans _ _ ih ih' => exact ih.trans ih'
            | edge h => cases h)
    rw [h]
    simp [graphComponentCount, singletons, closedVertices]
  | cons i indices ih =>
    have h := cycleGraphCount_cons i indices
    simp only [List.length_cons]
    omega

/-- A braid with knot closure has crossing count congruent to its gap count
modulo two. Each adjacent transposition switches the parity of the number
of cycles, from one per strand to a single cycle. -/
theorem word_length_parity_of_isKnot (b : Braid) (knot : IsKnot b) :
    b.word.length % 2 = b.gaps % 2 := by
  let indices := b.word.map Crossing.index
  let vs := closedVertices b.gaps 0
  let edges := cycleEdges indices
  let cs := edges.foldl joinComponents (singletons vs)
  have flat : cs.flatten.Perm vs := by
    simpa only [cs, flatten_singletons] using fold_flatten_perm edges (singletons vs)
  have nodup := flat.nodup_iff.mpr (closedVertices_nodup b.gaps 0)
  have valid := cycleEdges_valid indices
  have singletons_nonempty : ∀ c ∈ singletons vs, c ≠ [] := by
    intro c hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    simp
  have nz : ∀ c ∈ cs, c ≠ [] :=
    fold_nonempty _ _ singletons_nonempty
      (fun e he => by simpa only [flatten_singletons] using (valid e he).1)
  have single := (isKnot_iff_singleCycle b).mp knot
  have h0 : (0, 0) ∈ vs := mem_closedVertices.mpr ⟨Nat.le_refl _, Nat.zero_le _⟩
  obtain ⟨block, hb, hmem⟩ := List.mem_flatten.mp (flat.mem_iff.mpr h0)
  have same (c : List Vertex) (hc : c ∈ cs) : c = block := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c (nz c hc)
    have hv' := flat.mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hv⟩)
    obtain ⟨hr, hcol⟩ := mem_closedVertices.mp hv'
    have hrow : v.1 = 0 := by omega
    have path : Connected edges v (0, 0) := by
      have h := single ⟨v.2, Nat.lt_succ_of_le hcol⟩ 0
      change Connected edges (0, v.2) (0, 0) at h
      rw [show v = (0, v.2) from Prod.ext hrow rfl]
      exact h
    obtain ⟨d, hd, hdv, hd0⟩ := (together_fold_iff_connected edges vs
      (closedVertices_nodup _ _) valid hv').mpr path
    exact (component_eq_of_mem _ nodup hc hd hv hdv).trans
      (component_eq_of_mem _ nodup hd hb hd0 hmem)
  have csNodup : cs.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_flatten.mp nodup).2
    intro c d hc _ separate eq
    subst d
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c (nz c hc)
    exact separate v hv v hv rfl
  have hc : cs.length = 1 :=
    Nat.le_antisymm (csNodup.length_le_of_subset (fun c hm => List.mem_singleton.mpr (same c hm)))
      (List.length_pos_of_mem hb)
  have h := cycleGraphCount_parity indices
  change cs.length % 2 = (b.gaps + 1 + indices.length) % 2 at h
  rw [hc, show indices.length = b.word.length from List.length_map _] at h
  omega

end Jones.ClosurePermutation
