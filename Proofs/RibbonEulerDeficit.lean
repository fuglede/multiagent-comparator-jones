import Proofs.GraphComponentProjection

/-!
# Euler characteristic of ribbon subgraphs

Darts remain in the rotation after deleting a band. The two free
darts then trace the boundary of the corresponding vertex discs.
-/

namespace Jones.RibbonGraph

open ComponentGraph DirectedCutComponents

/-- The cycles of the rotation are the vertices of the ribbon graph. -/
structure Rotation where
  darts : List Vertex
  rotate : Vertex → Vertex
  nodup : darts.Nodup
  permutes : (darts.map rotate).Perm darts

/-- A dart is free if no band uses it as an end. -/
def Free (bands : List Edge) (a : Vertex) : Prop :=
  ∀ e ∈ bands, a ≠ e.1 ∧ a ≠ e.2

/-- The band matching fixes every free dart. -/
def mate : List Edge → Vertex → Vertex
  | [], a => a
  | e :: rest, a => if a = e.1 then e.2 else if a = e.2 then e.1 else mate rest a

theorem mate_of_free {bands : List Edge} {a : Vertex} (free : Free bands a) : mate bands a = a := by
  induction bands with
  | nil => rfl
  | cons e rest ih =>
    have off := free e (List.mem_cons_self ..)
    exact (by simp [mate, off.1, off.2, ih (fun f hf => free f (List.mem_cons_of_mem _ hf))])

private theorem mate_cases (bands : List Edge) (a : Vertex) :
    mate bands a = a ∨ (a, mate bands a) ∈ bands ∨ (mate bands a, a) ∈ bands := by
  induction bands with
  | nil => exact .inl rfl
  | cons e rest ih =>
    obtain ⟨x, y⟩ := e
    by_cases left : a = x
    · subst a
      simp [mate]
    by_cases right : a = y
    · subst a
      simp [mate, left]
    simpa only [mate, ite_eq_right left, ite_eq_right right] using
      ih.imp_right (Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))

/-- Each band uses two distinct darts and no dart belongs to two bands. -/
def Matching (r : Rotation) : List Edge → Prop
  | [] => True
  | e :: rest => e.1 ∈ r.darts ∧ e.2 ∈ r.darts ∧ e.1 ≠ e.2 ∧
      Free rest e.1 ∧ Free rest e.2 ∧ Matching r rest

theorem Matching.ends {r : Rotation} {bands : List Edge} (h : Matching r bands) :
    ∀ e ∈ bands, e.1 ∈ r.darts ∧ e.2 ∈ r.darts := by
  induction bands with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨ha, hb, _, _, _, tail⟩ := h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨ha,hb⟩
    · exact ih tail f hf

theorem Matching.tail {r : Rotation} {bands : List Edge} {e : Edge} (h : Matching r (e :: bands)) :
    Matching r bands := h.2.2.2.2.2

private def DisjointEnds (e f : Edge) : Prop :=
  ∀ a ∈ [e.1, e.2], a ∉ [f.1, f.2]

private theorem matching_iff (r : Rotation) (bands : List Edge) :
    Matching r bands ↔
      (∀ e ∈ bands, e.1 ∈ r.darts ∧ e.2 ∈ r.darts ∧ e.1 ≠ e.2) ∧
        bands.Pairwise DisjointEnds := by
  induction bands with
  | nil => simp [Matching]
  | cons e rest ih =>
    rw [List.pairwise_cons]
    constructor
    · rintro ⟨left,right,different,freeLeft,freeRight,tail⟩
      obtain ⟨ends, disjoint⟩ := ih.mp tail
      refine ⟨?_, ?_, disjoint⟩
      · intro f mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨left,right,different⟩
        · exact ends f mem
      · intro f mem a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using freeLeft f mem
        · simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using freeRight f mem
    · rintro ⟨ends, disjoint, pairwise⟩
      obtain ⟨left,right,different⟩ := ends e List.mem_cons_self
      refine ⟨left,right,different,?_,?_,ih.mpr ⟨fun f mem => ends f (List.mem_cons_of_mem _ mem),pairwise⟩⟩
      · intro f mem
        simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using
          disjoint f mem e.1 (by simp)
      · intro f mem
        simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using
          disjoint f mem e.2 (by simp)

theorem Matching.sublist {r : Rotation} {bands other : List Edge} (h : Matching r bands)
    (sub : other.Sublist bands) : Matching r other := by
  obtain ⟨ends, disjoint⟩ := (matching_iff r bands).mp h
  exact (matching_iff r other).mpr
    ⟨fun e mem => ends e (sub.subset mem), disjoint.sublist sub⟩

theorem Matching.perm {r : Rotation} {bands other : List Edge} (h : Matching r bands)
    (p : bands.Perm other) : Matching r other := by
  obtain ⟨ends, disjoint⟩ := (matching_iff r bands).mp h
  exact (matching_iff r other).mpr
    ⟨fun e mem => ends e (p.mem_iff.mpr mem), disjoint.perm p (fun h a ha hb => h a hb ha)⟩

/-- At each used dart, the boundary crosses exactly its incident band. -/
theorem Matching.mate_at {r : Rotation} {bands : List Edge} (h : Matching r bands)
    {e : Edge} (mem : e ∈ bands) : mate bands e.1 = e.2 ∧ mate bands e.2 = e.1 := by
  induction bands with
  | nil => simp at mem
  | cons f rest ih =>
    obtain ⟨_,_,different,freeLeft,freeRight,tail⟩ := h
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [mate, Ne.symm different]
    · obtain ⟨left,right⟩ := ih tail mem
      obtain ⟨a,b⟩ := freeLeft e mem
      obtain ⟨c,d⟩ := freeRight e mem
      simp [mate, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, left, right]

theorem Matching.mate_eq_of_perm {r : Rotation} {bands other : List Edge} (h : Matching r bands)
    (p : bands.Perm other) : mate bands = mate other := by
  have matched := h.perm p
  funext x
  rcases mate_cases bands x with same | left | right
  · rcases mate_cases other x with same' | left' | right'
    · exact same.trans same'.symm
    · exact (h.mate_at (p.mem_iff.mpr left')).1
    · exact (h.mate_at (p.mem_iff.mpr right')).2
  · exact (matched.mate_at (p.mem_iff.mp left)).1.symm
  · exact (matched.mate_at (p.mem_iff.mp right)).2.symm

namespace Rotation

open scoped Classical

variable (r : Rotation)

def orbitEdges (f : Vertex → Vertex) : List Edge :=
  r.darts.map (fun x => (x,f x))

def rotationEdges : List Edge := r.orbitEdges r.rotate

def graphEdges (bands : List Edge) : List Edge := r.rotationEdges ++ bands

/-- Follow a band and then advance around the new vertex disc.
A free dart advances directly around its own vertex disc. -/
def boundary (bands : List Edge) (x : Vertex) : Vertex := r.rotate (mate bands x)

def faceEdges (bands : List Edge) : List Edge := r.orbitEdges (r.boundary bands)

def vertexCount : Nat := graphComponentCount r.darts r.rotationEdges

def componentCount (bands : List Edge) : Nat := graphComponentCount r.darts (r.graphEdges bands)

def faceCount (bands : List Edge) : Nat := graphComponentCount r.darts (r.faceEdges bands)

/-- The Euler deficit equals twice the total genus in the usual
ribbon surface interpretation. The proofs use only finite graphs. -/
def deficit (bands : List Edge) : Int :=
  2 * (r.componentCount bands : Int) + bands.length - r.vertexCount - r.faceCount bands

private theorem orbitEdges_valid {f : Vertex → Vertex} (hf : (r.darts.map f).Perm r.darts)
    {e : Edge} (he : e ∈ r.orbitEdges f) : e.1 ∈ r.darts ∧ e.2 ∈ r.darts := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  exact ⟨hx, hf.mem_iff.mp (List.mem_map_of_mem hx)⟩

private theorem graphEdges_valid {bands : List Edge} (h : Matching r bands)
    (e : Edge) (he : e ∈ r.graphEdges bands) : e.1 ∈ r.darts ∧ e.2 ∈ r.darts := by
  rcases List.mem_append.mp he with he | he
  · exact r.orbitEdges_valid r.permutes he
  · exact h.ends e he

/-- Every boundary path stays in its underlying ribbon component. -/
theorem face_connected_graph {bands : List Edge} (h : Matching r bands) {a b : Vertex} :
    Connected (r.faceEdges bands) a b → Connected (r.graphEdges bands) a b := by
  apply Connected.map id _ _
  rintro ⟨x, y⟩ he
  obtain ⟨z, hz, eq⟩ := List.mem_map.mp he
  have hx : z = x := congrArg Prod.fst eq
  subst z
  have hy : r.rotate (mate bands x) = y := congrArg Prod.snd eq
  have extend (hm : mate bands x ∈ r.darts) :
      Connected (r.graphEdges bands) (mate bands x) y := by
    rw [← hy]
    exact .edge (List.mem_append_left _ (List.mem_map_of_mem hm))
  rcases mate_cases bands x with same | left | right
  · have mem : mate bands x ∈ r.darts := by rwa [same]
    simpa only [same, id_eq] using extend mem
  · exact (Connected.edge (List.mem_append_right _ left)).trans (extend (h.ends _ left).2)
  · exact (Connected.edge (List.mem_append_right _ right)).symm.trans (extend (h.ends _ right).1)

private theorem boundary_exchange {e : Edge} {bands : List Edge} (ha : e.1 ∈ r.darts)
    (hb : e.2 ∈ r.darts) (ne : e.1 ≠ e.2) (fa : Free bands e.1) (fb : Free bands e.2) :
    let f := r.boundary bands
    let es := cutEdges r.darts f e.1 e.2
    (es ++ [(e.1, f e.1), (e.2, f e.2)]).Perm (r.faceEdges bands) ∧
      (es ++ [(e.1, f e.2), (e.2, f e.1)]).Perm (r.faceEdges (e :: bands)) := by
  refine ⟨restore_edges_perm _ _ _ _ _ r.nodup ha hb ne (fun _ _ _ _ => rfl), ?_⟩
  have swapLeft : r.boundary (e :: bands) e.1 = r.boundary bands e.2 := by
    simp [boundary, mate, mate_of_free fb]
  have swapRight : r.boundary (e :: bands) e.2 = r.boundary bands e.1 := by
    simp [boundary, mate, Ne.symm ne, mate_of_free fa]
  rw [← swapLeft, ← swapRight]
  exact restore_edges_perm _ _ _ _ _ r.nodup ha hb ne
    (fun x _ offLeft offRight => by simp [boundary, mate, offLeft, offRight])

theorem boundary_permutes {bands : List Edge} (h : Matching r bands) :
    (r.darts.map (r.boundary bands)).Perm r.darts := by
  induction bands with
  | nil => exact r.permutes
  | cons e rest ih =>
    obtain ⟨ha,hb,ne,fa,fb,tail⟩ := h
    obtain ⟨oldEdges, newEdges⟩ := r.boundary_exchange ha hb ne fa fb
    have oldHeads := oldEdges.map Prod.snd
    have newHeads := newEdges.map Prod.snd
    simp only [faceEdges, orbitEdges, List.map_append, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def] at oldHeads newHeads
    exact newHeads.symm.trans (((List.Perm.swap _ _ []).append_left _).trans
      (oldHeads.trans (ih tail)))

private theorem boundary_classified {bands : List Edge} {e : Edge} (h : Matching r (e :: bands)) :
    (Connected (r.faceEdges bands) e.1 e.2 ∧ r.faceCount (e :: bands) = r.faceCount bands + 1) ∨
    (¬ Connected (r.faceEdges bands) e.1 e.2 ∧ r.faceCount (e :: bands) + 1 = r.faceCount bands) := by
  obtain ⟨ha,hb,ne,fa,fb,tail⟩ := h
  let f := r.boundary bands
  have perm := r.boundary_permutes tail
  have classified := swap_componentCount_classified r.darts f e.1 e.2 r.nodup perm ha hb ne
  obtain ⟨oldEdges, newEdges⟩ := r.boundary_exchange ha hb ne fa fb
  have connected x y :
      Connected (cutEdges r.darts f e.1 e.2 ++ [(e.1, f e.1), (e.2, f e.2)]) x y ↔
      Connected (r.faceEdges bands) x y :=
    ⟨Connected.map id _ _ (fun _ mem => .edge (oldEdges.mem_iff.mp mem)),
     Connected.map id _ _ (fun _ mem => .edge (oldEdges.mem_iff.mpr mem))⟩
  have oldCount : r.faceCount bands =
      graphComponentCount r.darts (cutEdges r.darts f e.1 e.2 ++ [(e.1, f e.1), (e.2, f e.2)]) :=
    graphComponentCount_perm r.darts r.nodup (fun _ => r.orbitEdges_valid perm) oldEdges.symm
  have matched : Matching r (e :: bands) := ⟨ha,hb,ne,fa,fb,tail⟩
  have newCount : r.faceCount (e :: bands) =
      graphComponentCount r.darts (cutEdges r.darts f e.1 e.2 ++ [(e.1, f e.2), (e.2, f e.1)]) :=
    graphComponentCount_perm r.darts r.nodup
      (fun _ => r.orbitEdges_valid (r.boundary_permutes matched)) newEdges.symm
  rw [oldCount, newCount]
  rcases classified with ⟨path,count⟩ | ⟨sep,count⟩
  · exact .inl ⟨(connected _ _).mp path, count.symm⟩
  · exact .inr ⟨fun path => sep ((connected _ _).mpr path), count⟩

private theorem component_count_insert {bands : List Edge} {e : Edge} (h : Matching r (e :: bands)) :
    if Connected (r.graphEdges bands) e.1 e.2 then
      r.componentCount (e :: bands) = r.componentCount bands
    else r.componentCount (e :: bands) + 1 = r.componentCount bands := by
  classical
  have perm : (r.graphEdges (e :: bands)).Perm (r.graphEdges bands ++ [e]) := by
    simpa only [graphEdges, List.singleton_append, List.append_assoc] using
      (List.perm_append_comm (l₁ := [e]) (l₂ := bands)).append_left r.rotationEdges
  have count := graphComponentCount_perm r.darts r.nodup (r.graphEdges_valid h) perm
  unfold componentCount
  rw [count]
  split
  · rename_i path
    apply graphComponentCount_congr _ _ _ r.nodup
      (fun f mem => r.graphEdges_valid h f (perm.mem_iff.mpr mem)) (r.graphEdges_valid h.tail)
    intro x y
    refine ⟨Connected.map id _ _ ?_, Connected.map id _ _ (fun _ mem => .edge (List.mem_append_left _ mem))⟩
    rintro ⟨x, y⟩ mem
    rcases List.mem_append.mp mem with old | new
    · exact .edge old
    · have eq := List.mem_singleton.mp new
      exact eq ▸ path
  · rename_i sep
    obtain ⟨ha,hb,_,_,_,tail⟩ := h
    exact graphComponentCount_append_bridge _ _ r.nodup (r.graphEdges_valid tail) ha hb sep

@[simp] theorem deficit_nil : r.deficit [] = 0 := by
  change 2 * (graphComponentCount r.darts (r.rotationEdges ++ []) : Int) + 0 -
    r.vertexCount - r.vertexCount = 0
  rw [List.append_nil]
  unfold vertexCount
  omega

/-- Inserting a band either preserves the Euler deficit or raises it by two.
The latter occurs exactly when the band joins two boundary circuits
in the same graph component. -/
theorem deficit_insert {bands : List Edge} {e : Edge} (h : Matching r (e :: bands)) :
    if Connected (r.graphEdges bands) e.1 e.2 ∧ ¬ Connected (r.faceEdges bands) e.1 e.2 then
      r.deficit (e :: bands) = r.deficit bands + 2
    else r.deficit (e :: bands) = r.deficit bands := by
  classical
  have counts := r.component_count_insert h
  rcases r.boundary_classified h with ⟨face, faceCount⟩ | ⟨face, faceCount⟩
  · have graph := r.face_connected_graph h.tail face
    simp only [graph, ite_true] at counts
    simp only [graph, true_and, face, not_true_eq_false, ite_false]
    unfold deficit
    simp only [List.length_cons]
    omega
  · by_cases graph : Connected (r.graphEdges bands) e.1 e.2
    · simp [graph] at counts
      simp only [graph, true_and, face, not_false_eq_true, ite_true]
      unfold deficit
      simp only [List.length_cons]
      omega
    · simp [graph] at counts
      simp only [graph, false_and, ite_false]
      unfold deficit
      simp only [List.length_cons]
      omega

theorem deficit_le_insert {bands : List Edge} {e : Edge} (h : Matching r (e :: bands)) :
    r.deficit bands ≤ r.deficit (e :: bands) := by
  classical
  have step := r.deficit_insert h
  split at step <;> omega

theorem deficit_nonneg {bands : List Edge} (h : Matching r bands) : 0 ≤ r.deficit bands := by
  induction bands with
  | nil => simp
  | cons e rest ih => exact Int.le_trans (ih h.tail) (r.deficit_le_insert h)

/-- Edge list order has no effect on a matched ribbon graph. -/
theorem deficit_perm {bands other : List Edge} (h : Matching r bands) (p : bands.Perm other) :
    r.deficit bands = r.deficit other := by
  have faces : r.faceEdges bands = r.faceEdges other := by
    unfold faceEdges boundary
    rw [h.mate_eq_of_perm p]
  have comps : r.componentCount bands = r.componentCount other :=
    graphComponentCount_perm r.darts r.nodup (r.graphEdges_valid h) (p.append_left r.rotationEdges)
  unfold deficit faceCount
  rw [faces, comps, p.length_eq]

private theorem deficit_le_append {extra bands : List Edge} (h : Matching r (extra ++ bands)) :
    r.deficit bands ≤ r.deficit (extra ++ bands) := by
  induction extra with
  | nil => exact Int.le_refl _
  | cons e rest ih => exact Int.le_trans (ih h.tail) (r.deficit_le_insert h)

/-- Deleting any selection of bands cannot increase the Euler deficit. -/
theorem deficit_le_sublist {bands full : List Edge} (h : Matching r full) (sub : bands.Sublist full) :
    r.deficit bands ≤ r.deficit full := by
  obtain ⟨extra, p⟩ := sub.exists_perm_append
  have reorder := p.trans (List.perm_append_comm (l₁ := bands) (l₂ := extra))
  rw [r.deficit_perm h reorder]
  exact r.deficit_le_append (h.perm reorder)

/-- The Euler equality of an ambient ribbon graph certifies the same
equality for every band subgraph with the inherited rotation. -/
theorem deficit_eq_zero_of_sublist {bands full : List Edge} (h : Matching r full)
    (sub : bands.Sublist full) (zero : r.deficit full = 0) : r.deficit bands = 0 := by
  have lower := r.deficit_nonneg (h.sublist sub)
  have upper := r.deficit_le_sublist h sub
  omega

/-- In a band subgraph with Euler equality, a new band within an
existing component must split one boundary circuit into two. -/
theorem face_split_of_deficit_zero {bands : List Edge} {e : Edge} (h : Matching r (e :: bands))
    (zero : r.deficit (e :: bands) = 0) (path : Connected (r.graphEdges bands) e.1 e.2) :
    Connected (r.faceEdges bands) e.1 e.2 ∧ r.faceCount (e :: bands) = r.faceCount bands + 1 := by
  rcases r.boundary_classified h with split | ⟨separate, _⟩
  · exact split
  · have step := r.deficit_insert h
    simp [path, separate] at step
    have nonneg := r.deficit_nonneg h.tail
    omega

/-- If every new band joins the same two old components and the enlarged
matching satisfies Euler equality, the first band merges boundary
circuits and each further band splits a circuit. -/
theorem face_count_add_parallel {bands extra : List Edge} {e : Edge}
    (h : Matching r (extra ++ e :: bands)) (zero : r.deficit (extra ++ e :: bands) = 0)
    (different : ¬ Connected (r.graphEdges bands) e.1 e.2)
    (parallel : ∀ f ∈ extra,
      (Connected (r.graphEdges bands) f.1 e.1 ∧ Connected (r.graphEdges bands) f.2 e.2) ∨
      (Connected (r.graphEdges bands) f.1 e.2 ∧ Connected (r.graphEdges bands) f.2 e.1)) :
    r.faceCount (extra ++ e :: bands) + 1 = r.faceCount bands + extra.length := by
  induction extra with
  | nil =>
    have distinctFaces : ¬ Connected (r.faceEdges bands) e.1 e.2 :=
      fun path => different (r.face_connected_graph h.tail path)
    rcases r.boundary_classified h with ⟨path,_⟩ | ⟨_,count⟩
    · exact (distinctFaces path).elim
    · simpa only [List.nil_append, List.length_nil, Nat.add_zero] using count
  | cons f rest ih =>
    let before := rest ++ e :: bands
    have oldPath {a b : Vertex} (path : Connected (r.graphEdges bands) a b) :
        Connected (r.graphEdges before) a b := by
      exact Connected.map id _ _ (fun g mem => by
        rcases List.mem_append.mp mem with rot | inBands
        · exact .edge (List.mem_append_left _ rot)
        · exact .edge (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ inBands)))) path
    have joined : Connected (r.graphEdges before) e.1 e.2 :=
      .edge (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
    have same : Connected (r.graphEdges before) f.1 f.2 := by
      rcases parallel f List.mem_cons_self with ⟨left,right⟩ | ⟨left,right⟩
      · exact (oldPath left).trans (joined.trans (oldPath right).symm)
      · exact (oldPath left).trans (joined.symm.trans (oldPath right).symm)
    have step := (r.face_split_of_deficit_zero h zero same).2
    have restZero := r.deficit_eq_zero_of_sublist h (List.Sublist.cons _ (List.Sublist.refl before)) zero
    have count := ih h.tail restZero (fun g mem => parallel g (List.mem_cons_of_mem _ mem))
    change r.faceCount (f :: before) + 1 = r.faceCount bands + (f :: rest).length
    simp only [List.length_cons]
    change r.faceCount (f :: before) = r.faceCount before + 1 at step
    change r.faceCount before + 1 = r.faceCount bands + rest.length at count
    omega

end Rotation

end Jones.RibbonGraph
