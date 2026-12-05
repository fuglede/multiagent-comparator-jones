import Proofs.KhovanovEuler
import Proofs.BraidFaceDifferential

/-!
# Uniform enumeration of resolution labelings

The same component partition enumerates the outputs of an edge
independently of the face in which the edge is used.
-/

namespace Jones.Khovanov.ResolutionLabeling

open ComponentGraph CutPermutation ResolutionComponents
open BraidFaceQuotient

def markedVertex : Vertex := (0, 0)

/-- All assignments of 1 and X on a list of circles, with no duplicates.
True denotes the X label. -/
def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => ((assignments k).map (false :: ·)) ++ ((assignments k).map (true :: ·))

theorem mem_assignments (k : Nat) (labels : List Bool) :
    labels ∈ assignments k ↔ labels.length = k := by
  induction k generalizing labels with
  | zero => simp [assignments]
  | succ k ih =>
    cases labels with
    | nil => simp [assignments]
    | cons hd tl =>
      cases hd <;> simp [assignments, ih]

theorem assignments_nodup (k : Nat) : (assignments k).Nodup := by
  induction k with
  | zero => simp [assignments]
  | succ k ih =>
    simp only [assignments, List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp ?_), List.pairwise_map.mpr (ih.imp ?_), ?_⟩
    · exact fun ne eq => ne (List.cons.inj eq).2
    · exact fun ne eq => ne (List.cons.inj eq).2
    · simp

def paint : List (List Vertex) → List Bool → (Vertex → Bool) → Vertex → Bool
  | block :: blocks, l :: labels, bg, v =>
    if block.contains v then l else paint blocks labels bg v
  | _, _, bg, v => bg v

def readLabels (blocks : List (List Vertex)) (color : Vertex → Bool) : List Bool :=
  blocks.map fun b => color (b.headD (0, 0))

theorem paint_outside (blocks : List (List Vertex)) (labels : List Bool) (bg : Vertex → Bool)
    {v : Vertex} (h : v ∉ blocks.flatten) :
    paint blocks labels bg v = bg v := by
  induction blocks generalizing labels with
  | nil => rfl
  | cons b blocks ih =>
    cases labels with
    | nil => rfl
    | cons l labels =>
      have hb : v ∉ b := fun hv => h (List.mem_flatten.mpr ⟨b, .head _, hv⟩)
      have ht : v ∉ blocks.flatten := fun hv => h (by simp [hv])
      simp [paint, hb, ih labels ht]

theorem paint_constant {blocks : List (List Vertex)} {labels : List Bool}
    (nd : blocks.flatten.Nodup) (len : labels.length = blocks.length)
    (bg : Vertex → Bool) {block : List Vertex} (hb : block ∈ blocks)
    {v w : Vertex} (hv : v ∈ block) (hw : w ∈ block) :
    paint blocks labels bg v = paint blocks labels bg w := by
  induction blocks generalizing labels with
  | nil => cases hb
  | cons b blocks ih =>
    cases labels with
    | nil => simp at len
    | cons l labels =>
      rcases List.mem_cons.mp hb with rfl | hb
      · simp [paint, hv, hw]
      · have d := List.nodup_append.mp (show (b ++ blocks.flatten).Nodup from nd)
        have outside {x : Vertex} (hx : x ∈ block) : x ∉ b :=
          fun hx' => d.2.2 x hx' x (List.mem_flatten.mpr ⟨block, hb, hx⟩) rfl
        simpa [paint, outside hv, outside hw] using ih d.2.1 (by simpa using len) hb

theorem readLabels_paint {blocks : List (List Vertex)} {labels : List Bool}
    (nd : blocks.flatten.Nodup) (len : labels.length = blocks.length)
    (nonempty : ∀ b ∈ blocks, b ≠ []) (bg : Vertex → Bool) :
    readLabels blocks (paint blocks labels bg) = labels := by
  induction blocks generalizing labels with
  | nil => exact List.eq_nil_of_length_eq_zero (by simpa using len) |>.symm
  | cons block rest ih =>
    cases labels with
    | nil => simp at len
    | cons l labels =>
      have headMem (b : List Vertex) (hb : b ∈ block :: rest) : b.headD (0, 0) ∈ b := by
        cases b with
        | nil => exact (nonempty _ hb rfl).elim
        | cons h t => simp
      simp only [readLabels, List.map_cons]
      rw [show paint (block :: rest) (l :: labels) bg (block.headD (0, 0)) = l by
        simp only [paint, List.contains_eq_mem, decide_eq_true_eq,
          ite_eq_left (headMem block (.head _))]]
      congr 1
      have d := List.nodup_append.mp (show (block ++ rest.flatten).Nodup from nd)
      calc
        _ = readLabels rest (paint rest labels bg) := by
          apply List.map_congr_left
          intro b hb
          have mem := headMem b (.tail _ hb)
          have outside : b.headD (0, 0) ∉ block := fun h =>
            d.2.2 _ h _ (List.mem_flatten.mpr ⟨b,hb,mem⟩) rfl
          simp only [paint, List.contains_eq_mem, decide_eq_true_eq, ite_eq_right outside]
        _ = labels := ih d.2.1 (by simpa using len) (fun b hb => nonempty b (.tail _ hb))

theorem paint_readLabels (blocks : List (List Vertex)) (color bg : Vertex → Bool)
    (constant : ∀ b ∈ blocks, ∀ v ∈ b, color v = color (b.headD (0, 0)))
    (outside : ∀ v, v ∉ blocks.flatten → color v = bg v) :
    paint blocks (readLabels blocks color) bg = color := by
  funext v
  have aux (cs : List (List Vertex))
      (const : ∀ b ∈ cs, ∀ w ∈ b, color w = color (b.headD (0, 0)))
      (out : v ∉ cs.flatten → color v = bg v) :
      paint cs (readLabels cs color) bg v = color v := by
    induction cs with
    | nil => exact (out (by simp)).symm
    | cons b rest ih =>
      by_cases h : v ∈ b
      · simpa [paint, readLabels, h] using (const b (.head _) v h).symm
      · simpa [paint, readLabels, h] using ih
          (fun c hc => const c (.tail _ hc))
          (fun hx => out (by simp [h,hx]))
  exact aux blocks constant (outside v)

theorem connected_grid {rows : ResolvedRows n} {v w : Vertex}
    (path : Connected (closedEdges rows) v w) :
    v = w ∨ v ∈ closedVertices n rows.length ∧ w ∈ closedVertices n rows.length := by
  induction path with
  | refl _ => exact .inl rfl
  | edge h => exact .inr (closedEdges_endpoints h)
  | symm _ ih =>
    rcases ih with h | ⟨hv,hw⟩
    · exact .inl h.symm
    · exact .inr ⟨hw,hv⟩
  | trans _ _ left right =>
    rcases left with rfl | ⟨hv, hm⟩
    · exact right
    · rcases right with rfl | ⟨_, hw⟩
      · exact .inr ⟨hv, hm⟩
      · exact .inr ⟨hv,hw⟩

private theorem grid_nodup (rows : ResolvedRows n) : (closedComponents rows).flatten.Nodup :=
  (closedComponents_flatten_perm rows).nodup_iff.mpr (closedVertices_nodup _ _)

theorem paint_coloring (rows : ResolvedRows n) {labels : List Bool}
    (len : labels.length = (closedComponents rows).length) (bg : Vertex → Bool) :
    Coloring (closedEdges rows) (paint (closedComponents rows) labels bg) := by
  intro v w path
  rcases connected_grid path with rfl | ⟨hv,_⟩
  · rfl
  · obtain ⟨b,hb,hvb,hwb⟩ := (closedComponents_connected rows hv).mpr path
    exact paint_constant (grid_nodup rows) len bg hb hvb hwb

theorem paint_coloring_read (rows : ResolvedRows n) {color bg : Vertex → Bool}
    (h : Coloring (closedEdges rows) color)
    (out : ∀ v, v ∉ closedVertices n rows.length → color v = bg v) :
    paint (closedComponents rows) (readLabels (closedComponents rows) color) bg = color := by
  apply paint_readLabels
  · intro b hb v hv
    have nonempty := closedComponents_nonempty hb
    have headMem : b.headD (0, 0) ∈ b := by cases b <;> simp_all
    have hv' := (closedComponents_flatten_perm rows).mem_iff.mp
      (List.mem_flatten.mpr ⟨b,hb,hv⟩)
    exact h ((closedComponents_connected rows hv').mp ⟨b,hb,hv,headMem⟩)
  · intro v hv
    exact out v (fun h => hv ((closedComponents_flatten_perm rows).mem_iff.mpr h))

/-- Enumerate all colorings of a resolution with a prescribed background
outside the vertex grid. -/
def colorings (rows : ResolvedRows n) (bg : Vertex → Bool) : List (Vertex → Bool) :=
  (assignments (closedComponents rows).length).map fun l => paint (closedComponents rows) l bg

theorem colorings_nodup (rows : ResolvedRows n) (bg : Vertex → Bool) :
    (colorings rows bg).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ (assignments_nodup (closedComponents rows).length)
  intro x y hx hy ne eq
  have recover l (hl : l ∈ assignments (closedComponents rows).length) :=
    readLabels_paint (grid_nodup rows) ((mem_assignments _ _).mp hl)
      (fun _ hb => closedComponents_nonempty hb) bg
  exact ne ((recover x hx).symm.trans
    ((congrArg (readLabels (closedComponents rows)) eq).trans (recover y hy)))

theorem mem_colorings (rows : ResolvedRows n) {bg color : Vertex → Bool} :
    color ∈ colorings rows bg ↔
      Coloring (closedEdges rows) color ∧
        ∀ v, v ∉ closedVertices n rows.length → color v = bg v := by
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    exact ⟨paint_coloring rows ((mem_assignments _ _).mp hl) bg,
      fun v hv => paint_outside _ _ _ (fun h => hv ((closedComponents_flatten_perm rows).mem_iff.mp h))⟩
  · rintro ⟨h,out⟩
    exact List.mem_map.mpr ⟨readLabels (closedComponents rows) color,
      (mem_assignments _ _).mpr (List.length_map _), paint_coloring_read rows h out⟩

/-- An edge defined from its two resolutions and the two saddle sources.
It enumerates the outputs from the whole target partition. -/
noncomputable def saddleImages (rows next : ResolvedRows n) (u v : Vertex)
    (input : Vertex → Bool) : List (Vertex → Bool) := by
  classical
  exact (colorings next input).filter (fun out => decide (SaddleAllowed (closedEdges rows) u v input out))

theorem saddleImages_nodup (rows next : ResolvedRows n) (u v : Vertex) (input : Vertex → Bool) :
    (saddleImages rows next u v input).Nodup :=
  (colorings_nodup next input).filter _

theorem mem_saddleImages (rows next : ResolvedRows n) (u v : Vertex)
    (len : next.length = rows.length)
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length)
    (input out : Vertex → Bool) :
    out ∈ saddleImages rows next u v input ↔
      Coloring (closedEdges next) out ∧ SaddleAllowed (closedEdges rows) u v input out := by
  classical
  simp only [saddleImages, List.mem_filter, mem_colorings, decide_eq_true_eq]
  constructor
  · exact fun ⟨⟨col,_⟩,saddle⟩ => ⟨col,saddle⟩
  · rintro ⟨col,saddle⟩
    refine ⟨⟨col, ?_⟩,saddle⟩
    intro w hw
    rw [len] at hw
    have outside (x : Vertex) (hx : x ∈ closedVertices n rows.length) :
        ¬ Connected (closedEdges rows) x w := by
      intro path
      rcases connected_grid path with rfl | ⟨_,hw'⟩
      · exact hw hx
      · exact hw hw'
    exact (saddle.1 w ⟨outside u hu, outside v hv⟩).symm

open SmoothingOrientation FourTailFaces

/-- The uniform edge enumeration meets the local face specification. -/
theorem enumerates_on_face (face : Face n) (corner next : Face.Corner) (s : Saddle) :
    face.Enumerates corner next s (saddleImages ((face.rowsAt corner).map toRouting)
      ((face.rowsAt next).map toRouting) (face.tailVertex s.left) (face.tailVertex s.right)) := by
  intro input _
  have len (c : Face.Corner) : ((face.rowsAt c).map toRouting).length = face.rows.length := by
    cases c <;> simp [Face.rowsAt, Face.firstCorner, Face.secondCorner, Face.finalCorner]
  have grid (i : Port) :
      face.tailVertex i ∈ closedVertices n ((face.rowsAt corner).map toRouting).length := by
    rw [len, mem_closedVertices]
    exact face.tailVertex_in_grid i
  exact ⟨saddleImages_nodup ..,
    fun out => mem_saddleImages _ _ _ _ ((len next).trans (len corner).symm)
      (grid s.left) (grid s.right) input out⟩


noncomputable def faceEdge (face : Face n) (corner next : Face.Corner) (s : Saddle)
    (input : Vertex → Bool) : List (Vertex → Bool) :=
  saddleImages ((face.rowsAt corner).map toRouting) ((face.rowsAt next).map toRouting)
    (face.tailVertex s.left) (face.tailVertex s.right) input

theorem faceEdge_preservesMark (face : Face n) (corner next : Face.Corner) (s : Saddle)
    (perm : face.permutationAt next = switch (face.permutationAt corner) s)
    {input output : Vertex → Bool} (colored : Coloring (face.graph corner) input)
    (h : output ∈ faceEdge face corner next s input)
    {mark : Vertex} (marked : input mark = true) : output mark = true :=
  face.step_preserves_mark corner s
    ((face.edge_perm corner next s perm (enumerates_on_face face corner next s) colored).mem_iff.mp h)
    colored marked

theorem uniform_face_commutes (face : Face n) {input : Vertex → Bool}
    (colored : Coloring (face.graph .start) input) :
    ((faceEdge face .start .first .first input).flatMap (faceEdge face .first .finish .second)).Perm
      ((faceEdge face .start .second .second input).flatMap (faceEdge face .second .finish .first)) :=
  face.commute_of_enumerations (enumerates_on_face face .start .first .first)
    (enumerates_on_face face .start .second .second) (enumerates_on_face face .first .finish .second)
    (enumerates_on_face face .second .finish .first) colored

end Jones.Khovanov.ResolutionLabeling
