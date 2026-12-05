import Proofs.SmoothingBlockReduction

/-!
# Extending a local smoothing block by straight strands

A local block can sit on any selected columns of a larger braid.
Each occupied generator must still join consecutive columns. The
complementary columns run straight through the block.
-/

namespace Jones.SmoothingBlockReduction

open ComponentGraph ResolutionComponents

private def throughEdge (r c : Nat) : Edge := ((r,c),(r+1,c))

private def pairEdges (r i : Nat) : Routing → List Edge
  | .crossed => [((r,i),(r+1,i+1)), ((r,i+1),(r+1,i))]
  | .vertical => [throughEdge r i, throughEdge r (i+1)]
  | .capCup => [((r,i),(r,i+1)), ((r+1,i),(r+1,i+1))]

private theorem rowParts (r : Nat) (i : Fin n) (route : Routing) :
    rowEdges r i route = pairEdges r i.val route ++
      ((List.range (n+1)).filter fun c => c != i.val && c != i.val+1).map (throughEdge r) := by
  cases route <;> rfl

/-- An embedding retaining both endpoints of each generator used in the
local block. The unused gaps need no adjacency condition. -/
structure Embedding (k n : Nat) (rows : Rows k) where
  column : Nat → Nat
  gap : Fin k → Fin n
  valid : ∀ c ≤ k, column c ≤ n
  injective : ∀ x ≤ k, ∀ y ≤ k, column x = column y → x = y
  adjacent : ∀ row ∈ rows,
    column row.1.val = (gap row.1).val ∧ column (row.1.val+1) = (gap row.1).val+1

/-- Enlarge a boundary diagram by placing its columns according to
`column` and using straight paths in the unoccupied columns. -/
def embedDiagram (k n : Nat) (column : Nat → Nat) (diagram : List Edge) : List Edge :=
  let move (v : Vertex) : Vertex :=
    if v.2 = k + 1 then (v.1, n + 1) else (v.1, column v.2)
  let occupied := (List.range (k+1)).map column
  (diagram.map fun (x,y) => (move x, move y)) ++
    ((List.range (n+1)).filter fun c => !(occupied.contains c)).map (throughEdge 0)

namespace Embedding

variable {k n : Nat} {rows : Rows k} (emb : Embedding k n rows)

def widen : Rows n := rows.map fun row => (emb.gap row.1, row.2)
private def liftVertex (v : Vertex) : Vertex := (v.1, emb.column v.2)

private def liftOutput (v : Vertex) : Vertex :=
  if v.2 = k + 1 then (v.1, n + 1) else emb.liftVertex v

private def onEdge (f : Vertex → Vertex) (e : Edge) : Edge := (f e.1,f e.2)

private def active (c : Nat) : Prop := ∃ i ≤ k, emb.column i = c

private def activeCols : List Nat := (List.range (k+1)).map emb.column

private theorem mem_activeCols (c : Nat) : c ∈ emb.activeCols ↔ emb.active c := by
  simp only [activeCols, active, List.mem_map, List.mem_range, Nat.lt_succ_iff]

private theorem liftVertex_valid (r : Nat) (v : Vertex) (hv : v ∈ closedVertices k r) :
    emb.liftVertex v ∈ closedVertices n r := by
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  exact mem_closedVertices.mpr ⟨hr, emb.valid _ hc⟩

private theorem liftOutput_on_grid (r : Nat) (v : Vertex) (hv : v ∈ closedVertices k r) :
    emb.liftOutput v = emb.liftVertex v := by
  have hc := (mem_closedVertices.mp hv).2
  simp [liftOutput, show v.2 ≠ k+1 by omega]

private theorem liftOutput_valid (v : Vertex) (circles : Nat)
    (hv : v ∈ closedVertices k 1 ++ circleVertices k circles) :
    emb.liftOutput v ∈ closedVertices n 1 ++ circleVertices n circles := by
  rcases List.mem_append.mp hv with grid | marker
  · rw [emb.liftOutput_on_grid _ _ grid]
    exact List.mem_append_left _ (emb.liftVertex_valid _ _ grid)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp marker
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,by simp [liftOutput]⟩)

private theorem liftOutput_injective (circles : Nat) (u v : Vertex)
    (hu : u ∈ closedVertices k 1 ++ circleVertices k circles)
    (hv : v ∈ closedVertices k 1 ++ circleVertices k circles)
    (eq : emb.liftOutput u = emb.liftOutput v) : u = v := by
  rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
  · rw [emb.liftOutput_on_grid _ _ hu, emb.liftOutput_on_grid _ _ hv] at eq
    have row := congrArg Prod.fst eq
    exact Prod.ext row
      (emb.injective _ (mem_closedVertices.mp hu).2 _ (mem_closedVertices.mp hv).2
        (congrArg Prod.snd eq))
  · have col := congrArg Prod.snd eq
    rw [emb.liftOutput_on_grid _ _ hu] at col
    simp only [liftVertex, liftOutput, circleVertex_column hv, ↓reduceIte] at col
    have := emb.valid _ (mem_closedVertices.mp hu).2
    omega
  · have col := congrArg Prod.snd eq
    rw [emb.liftOutput_on_grid _ _ hv] at col
    simp only [liftVertex, liftOutput, circleVertex_column hu, ↓reduceIte] at col
    have := emb.valid _ (mem_closedVertices.mp hv).2
    omega
  · simp only [liftOutput, circleVertex_column hu, circleVertex_column hv, ↓reduceIte] at eq
    have row := congrArg Prod.fst eq
    exact Prod.ext row ((circleVertex_column hu).trans (circleVertex_column hv).symm)

private theorem pairEdges_lift (r : Nat) (row : Fin k × Routing) (hr : row ∈ rows) :
    (pairEdges r row.1.val row.2).map (onEdge emb.liftVertex) =
      pairEdges r (emb.gap row.1).val row.2 := by
  obtain ⟨i,route⟩ := row
  have ⟨left,right⟩ := emb.adjacent (i,route) hr
  cases route <;> simp [onEdge, liftVertex, pairEdges, throughEdge, left, right]

private theorem rowEdge_iff (r : Nat) (row : Fin k × Routing) (hr : row ∈ rows) (e : Edge) :
    e ∈ rowEdges r (emb.gap row.1) row.2 ↔
      (∃ h ∈ rowEdges r row.1 row.2, onEdge emb.liftVertex h = e) ∨
        ∃ c ≤ n, ¬ emb.active c ∧ e = throughEdge r c := by
  have ⟨lo,hi⟩ := emb.adjacent row hr
  have li : row.1.val ≤ k := by have := row.1.isLt; omega
  have ri : row.1.val + 1 ≤ k := row.1.isLt
  have apart (c : Nat) (missing : ¬ emb.active c) :
      c ≠ (emb.gap row.1).val ∧ c ≠ (emb.gap row.1).val + 1 := by
    exact ⟨fun h => missing ⟨row.1.val,li,lo.trans h.symm⟩,
      fun h => missing ⟨row.1.val+1,ri,hi.trans h.symm⟩⟩
  rw [rowParts, List.mem_append]
  constructor
  · rintro (pair | through)
    · rw [← emb.pairEdges_lift r row hr] at pair
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp pair
      exact .inl ⟨h, by rw [rowParts]; exact List.mem_append_left _ hh, rfl⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp through
      obtain ⟨within, gap⟩ := List.mem_filter.mp hc
      have valid : c ≤ n := Nat.le_of_lt_succ (List.mem_range.mp within)
      have separated : c ≠ (emb.gap row.1).val ∧ c ≠ (emb.gap row.1).val+1 := by simpa using gap
      by_cases existsCol : emb.active c
      · obtain ⟨i,hi',heq⟩ := existsCol
        have left : i ≠ row.1.val := fun h => separated.1 (heq.symm.trans ((congrArg emb.column h).trans lo))
        have right : i ≠ row.1.val+1 := fun h => separated.2 (heq.symm.trans ((congrArg emb.column h).trans hi))
        refine .inl ⟨throughEdge r i, ?_, by simp [onEdge,liftVertex,throughEdge,heq]⟩
        rw [rowParts]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i,
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [left,right]⟩,rfl⟩)
      · exact .inr ⟨c,valid,existsCol,rfl⟩
  · rintro (⟨h,hh,rfl⟩ | ⟨c,hc,missing,rfl⟩)
    · rw [rowParts, List.mem_append] at hh
      rcases hh with pair | through
      · exact .inl (emb.pairEdges_lift r row hr ▸ List.mem_map_of_mem pair)
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp through
        obtain ⟨within,gap⟩ := List.mem_filter.mp hc
        have valid : c ≤ k := Nat.le_of_lt_succ (List.mem_range.mp within)
        have separated : c ≠ row.1.val ∧ c ≠ row.1.val + 1 := by simpa using gap
        have left : emb.column c ≠ (emb.gap row.1).val :=
          fun h => separated.1 (emb.injective _ valid _ li (h.trans lo.symm))
        have right : emb.column c ≠ (emb.gap row.1).val+1 :=
          fun h => separated.2 (emb.injective _ valid _ ri (h.trans hi.symm))
        exact .inr (List.mem_map.mpr ⟨emb.column c,
          List.mem_filter.mpr ⟨List.mem_range.mpr (by have := emb.valid c valid; omega),
            by simp [left,right]⟩,rfl⟩)
    · obtain ⟨left,right⟩ := apart c missing
      exact .inr (List.mem_map.mpr ⟨c,
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [left,right]⟩,rfl⟩)

private theorem openEdge_iff (e : Edge) :
    e ∈ openEdges 0 emb.widen ↔
      (∃ h ∈ openEdges 0 rows, onEdge emb.liftVertex h = e) ∨
        ∃ r < rows.length, ∃ c ≤ n, ¬ emb.active c ∧ e = throughEdge r c := by
  simp only [widen, openEdges, List.zipIdx_map, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨row,r⟩,hr,he⟩
    have hr' := List.fst_mem_of_mem_zipIdx hr
    change e ∈ rowEdges r (emb.gap row.1) row.2 at he
    rcases (emb.rowEdge_iff r row hr' e).1 he with ⟨f,hf,rfl⟩ | ⟨c,hc,missing,rfl⟩
    · exact .inl ⟨f,⟨_,hr,hf⟩,rfl⟩
    · exact .inr ⟨r,(List.mem_zipIdx' hr).1,c,hc,missing,rfl⟩
  · rintro (⟨h,⟨⟨row,r⟩,hr,hh⟩,rfl⟩ | ⟨r,hr,c,hc,missing,rfl⟩)
    · exact ⟨(row,r),hr,(emb.rowEdge_iff _ _ (List.fst_mem_of_mem_zipIdx hr) _).2 (.inl ⟨h,hh,rfl⟩)⟩
    · have hrow : (rows[r],r) ∈ rows.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr)
      exact ⟨(rows[r],r),hrow,(emb.rowEdge_iff _ _ (List.getElem_mem hr) _).2
        (.inr ⟨c,hc,missing,rfl⟩)⟩

private theorem path_lift {x y : Vertex} (h : Connected (openEdges 0 rows) x y) :
    Connected (openEdges 0 emb.widen) (emb.liftVertex x) (emb.liftVertex y) :=
  h.map _ _ _ (fun e he => .edge ((emb.openEdge_iff _).2 (.inl ⟨e,he,rfl⟩)))

private theorem inactive_vertical (c : Nat) (hc : c ≤ n) (missing : ¬ emb.active c)
    (r : Nat) (hr : r ≤ rows.length) : Connected (openEdges 0 emb.widen) (0,c) (r,c) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    exact (ih (by omega)).trans (.edge ((emb.openEdge_iff _).2 (.inr ⟨r,by omega,c,hc,missing,rfl⟩)))

/-- A path in the local grid lifts to the same rows on the embedded columns. -/
theorem connected_embedded {x y : Vertex} (h : Connected (openEdges 0 rows) x y) :
    Connected (openEdges 0 emb.widen) (x.1,emb.column x.2) (y.1,emb.column y.2) :=
  emb.path_lift h

/-- A column outside the embedding is connected straight through the local block. -/
theorem connected_unoccupied (r c : Nat) (hr : r ≤ rows.length) (hc : c ≤ n)
    (missing : ∀ i ≤ k, emb.column i ≠ c) : Connected (openEdges 0 emb.widen) (0,c) (r,c) := by
  apply emb.inactive_vertical c hc _ r hr
  rintro ⟨i,hi,eq⟩
  exact missing i hi eq

private noncomputable def lower (c : Nat) (h : emb.active c) : Nat := Classical.choose h
private theorem lower_bound (c : Nat) (h : emb.active c) : emb.lower c h ≤ k := (Classical.choose_spec h).1
private theorem lower_value (c : Nat) (h : emb.active c) : emb.column (emb.lower c h) = c :=
  (Classical.choose_spec h).2

private noncomputable def project (red : Reduction rows diagram circles) (v : Vertex) : Vertex := by
  classical
  exact if h : emb.active v.2 then
    emb.liftOutput (red.project (v.1,emb.lower v.2 h))
  else if v.1 = rows.length then (1,v.2) else (0,v.2)

private theorem project_lift (red : Reduction rows diagram circles) (v : Vertex)
    (hv : v ∈ closedVertices k rows.length) :
    emb.project red (emb.liftVertex v) = emb.liftOutput (red.project v) := by
  classical
  have bound := (mem_closedVertices.mp hv).2
  have active : emb.active (emb.column v.2) := ⟨v.2,bound,rfl⟩
  have lowerEq := emb.injective _ (emb.lower_bound _ active) _ bound (emb.lower_value _ active)
  simp only [project, liftVertex, active, dite_eq_left, lowerEq]

private def complement (emb : Embedding k n rows) : List Edge :=
  ((List.range (n+1)).filter fun c => !(emb.activeCols.contains c)).map (throughEdge 0)

def widenDiagram (diagram : List Edge) : List Edge :=
  embedDiagram k n emb.column diagram

private theorem complement_iff (e : Edge) :
    e ∈ emb.complement ↔ ∃ c ≤ n, ¬ emb.active c ∧ e = throughEdge 0 c := by
  simp only [complement, List.mem_map, List.mem_filter, List.mem_range,
    Nat.lt_succ_iff, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, emb.mem_activeCols]
  exact ⟨fun ⟨c,⟨hc,hm⟩,eq⟩ => ⟨c,hc,hm,eq.symm⟩, fun ⟨c,hc,hm,eq⟩ => ⟨c,⟨hc,hm⟩,eq.symm⟩⟩

private theorem project_top (red : Reduction rows diagram circles) (c : Nat) :
    emb.project red (0,c) = (0,c) := by
  classical
  by_cases h : emb.active c
  · simp only [project, h, ↓reduceDIte, red.top _ (emb.lower_bound _ h)]
    simp [liftOutput, liftVertex, show emb.lower c h ≠ k+1 by have := emb.lower_bound c h; omega,
      emb.lower_value c h]
  · have pos := red.height_pos
    simp [project,h,show 0 ≠ rows.length by omega]

private theorem project_bottom (red : Reduction rows diagram circles) (c : Nat) :
    emb.project red (rows.length,c) = (1,c) := by
  classical
  by_cases h : emb.active c
  · simp only [project, h, ↓reduceDIte, red.bottom _ (emb.lower_bound _ h)]
    simp [liftOutput,liftVertex,show emb.lower c h ≠ k+1 by have := emb.lower_bound c h; omega,
      emb.lower_value c h]
  · simp [project,h]

private theorem project_vertices (red : Reduction rows diagram circles) (v : Vertex)
    (hv : v ∈ closedVertices n rows.length) :
    emb.project red v ∈ closedVertices n 1 ++ circleVertices n circles := by
  classical
  obtain ⟨r,c⟩ := v
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  by_cases h : emb.active c
  · simp only [project,h,↓reduceDIte]
    exact emb.liftOutput_valid _ _ (red.vertices _ (mem_closedVertices.mpr ⟨hr,emb.lower_bound c h⟩))
  · simp only [project,h,↓reduceDIte]
    apply List.mem_append_left
    split
    · exact mem_closedVertices.mpr ⟨Nat.le_refl _,hc⟩
    · exact mem_closedVertices.mpr ⟨Nat.zero_le _,hc⟩

private theorem project_onto (red : Reduction rows diagram circles) (v : Vertex)
    (hv : v ∈ closedVertices n 1 ++ circleVertices n circles) :
    ∃ x ∈ closedVertices n rows.length, emb.project red x = v := by
  rcases List.mem_append.mp hv with grid | marker
  · obtain ⟨r,c⟩ := v
    obtain ⟨hr,hc⟩ := mem_closedVertices.mp grid
    change r ≤ 1 at hr
    change c ≤ n at hc
    have h : r = 0 ∨ r = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨(0,c),mem_closedVertices.mpr ⟨by simp,hc⟩,emb.project_top red c⟩
    · exact ⟨(rows.length,c),mem_closedVertices.mpr ⟨Nat.le_refl _,hc⟩,emb.project_bottom red c⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp marker
    have mem : (i,k+1) ∈ closedVertices k 1 ++ circleVertices k circles :=
      List.mem_append_right _ (List.mem_map_of_mem hi)
    obtain ⟨x,hx,eq⟩ := red.onto _ mem
    refine ⟨emb.liftVertex x,emb.liftVertex_valid _ _ hx,?_⟩
    rw [emb.project_lift red _ hx,eq]
    simp [liftOutput]

private theorem project_fiber (red : Reduction rows diagram circles)
    (x : Vertex) (hx : x ∈ closedVertices n rows.length)
    (y : Vertex) (hy : y ∈ closedVertices n rows.length)
    (eq : emb.project red x = emb.project red y) :
    Connected (openEdges 0 emb.widen) x y := by
  classical
  obtain ⟨xr,xc⟩ := x
  obtain ⟨yr,yc⟩ := y
  obtain ⟨hrx,hcx⟩ := mem_closedVertices.mp hx
  obtain ⟨hry,hcy⟩ := mem_closedVertices.mp hy
  by_cases h₁ : emb.active xc <;> by_cases h₂ : emb.active yc
  · simp only [project,h₁,h₂,↓reduceDIte] at eq
    have px : (xr,emb.lower xc h₁) ∈ closedVertices k rows.length :=
      mem_closedVertices.mpr ⟨hrx,emb.lower_bound _ h₁⟩
    have py : (yr,emb.lower yc h₂) ∈ closedVertices k rows.length :=
      mem_closedVertices.mpr ⟨hry,emb.lower_bound _ h₂⟩
    have path := emb.path_lift (red.fiber _ px _ py
      (emb.liftOutput_injective circles _ _ (red.vertices _ px) (red.vertices _ py) eq))
    simpa [liftVertex, emb.lower_value] using path
  · have px : (xr,emb.lower xc h₁) ∈ closedVertices k rows.length :=
      mem_closedVertices.mpr ⟨hrx,emb.lower_bound _ h₁⟩
    have col := congrArg Prod.snd eq
    simp only [project,h₁,h₂,↓reduceDIte] at col
    have out := red.vertices _ px
    rcases List.mem_append.mp out with grid | marker
    · rw [emb.liftOutput_on_grid _ _ grid] at col
      have eqCol : emb.column (red.project (xr,emb.lower xc h₁)).2 = yc := by
        split at col <;> exact col
      exact (h₂ ⟨_,(mem_closedVertices.mp grid).2,eqCol⟩).elim
    · simp only [liftOutput,circleVertex_column marker,↓reduceIte] at col
      change yc ≤ n at hcy
      split at col <;> omega
  · have py : (yr,emb.lower yc h₂) ∈ closedVertices k rows.length :=
      mem_closedVertices.mpr ⟨hry,emb.lower_bound _ h₂⟩
    have col := congrArg Prod.snd eq.symm
    simp only [project,h₁,h₂,↓reduceDIte] at col
    have out := red.vertices _ py
    rcases List.mem_append.mp out with grid | marker
    · rw [emb.liftOutput_on_grid _ _ grid] at col
      have eqCol : emb.column (red.project (yr,emb.lower yc h₂)).2 = xc := by
        split at col <;> exact col
      exact (h₁ ⟨_,(mem_closedVertices.mp grid).2,eqCol⟩).elim
    · simp only [liftOutput,circleVertex_column marker,↓reduceIte] at col
      change xc ≤ n at hcx
      split at col <;> omega
  · have col := congrArg Prod.snd eq
    simp only [project,h₁,h₂,↓reduceDIte] at col
    have same : xc = yc := by split at col <;> split at col <;> exact col
    subst yc
    exact (emb.inactive_vertical xc hcx h₁ xr hrx).symm.trans (emb.inactive_vertical xc hcx h₁ yr hry)

/-- Add straight strands outside the columns of a verified reduction. -/
noncomputable def reduction (red : Reduction rows diagram circles) :
    Reduction emb.widen (emb.widenDiagram diagram) circles where
  height_pos := by simpa [widen] using red.height_pos
  project := emb.project red
  top c _ := emb.project_top red c
  bottom c _ := by simpa [widen] using emb.project_bottom red c
  diagram_valid := by
    intro e he
    rcases List.mem_append.mp he with left | right
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp left
      obtain ⟨hx,hy⟩ := red.diagram_valid f hf
      change emb.liftOutput f.1 ∈ closedVertices n 1 ∧ emb.liftOutput f.2 ∈ closedVertices n 1
      rw [emb.liftOutput_on_grid _ _ hx,emb.liftOutput_on_grid _ _ hy]
      exact ⟨emb.liftVertex_valid _ _ hx,emb.liftVertex_valid _ _ hy⟩
    · obtain ⟨c,hc,_,rfl⟩ := (emb.complement_iff e).1 right
      exact ⟨mem_closedVertices.mpr ⟨Nat.zero_le _,hc⟩,mem_closedVertices.mpr ⟨Nat.le_refl _,hc⟩⟩
  vertices := by simpa [widen] using emb.project_vertices red
  onto := by simpa [widen] using emb.project_onto red
  fiber := by simpa [widen] using emb.project_fiber red
  edges := by
    intro e he
    rcases (emb.openEdge_iff e).1 he with ⟨f,hf,rfl⟩ | ⟨r,hr,c,hc,missing,rfl⟩
    · obtain ⟨hx,hy⟩ := openEdges_valid rows f hf
      change Connected (emb.widenDiagram diagram)
        (emb.project red (emb.liftVertex f.1)) (emb.project red (emb.liftVertex f.2))
      rw [emb.project_lift red _ hx,emb.project_lift red _ hy]
      exact (red.edges f hf).map emb.liftOutput _ _ (fun e h => .edge
        (List.mem_append_left _ (List.mem_map_of_mem h)))
    · classical
      have before : r ≠ rows.length := by omega
      change Connected (emb.widenDiagram diagram) (emb.project red (r,c)) (emb.project red (r+1,c))
      by_cases last : r + 1 = rows.length
      · rw [last,emb.project_bottom red c]
        simp only [project,missing,↓reduceDIte,before,↓reduceIte]
        exact .edge (List.mem_append_right _ ((emb.complement_iff _).2 ⟨c,hc,missing,rfl⟩))
      · simp only [project,missing,↓reduceDIte,before,last,↓reduceIte]
        exact .refl _
  lifts := by
    intro e he
    rcases List.mem_append.mp he with left | right
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp left
      obtain ⟨x,hx,y,hy,eqx,eqy,path⟩ := red.lifts f hf
      refine ⟨emb.liftVertex x,by simpa [widen] using emb.liftVertex_valid _ _ hx,
        emb.liftVertex y,by simpa [widen] using emb.liftVertex_valid _ _ hy,?_,?_,emb.path_lift path⟩
      · rw [emb.project_lift red _ hx,eqx]
        rfl
      · rw [emb.project_lift red _ hy,eqy]
        rfl
    · obtain ⟨c,hc,missing,rfl⟩ := (emb.complement_iff e).1 right
      refine ⟨(0,c),mem_closedVertices.mpr ⟨by simp,hc⟩,
        (rows.length,c),mem_closedVertices.mpr ⟨by simp [widen],hc⟩,
        emb.project_top red c,emb.project_bottom red c,emb.inactive_vertical c hc missing _ (Nat.le_refl _)⟩

/-- A vertex sent to an interior-circle marker keeps that marker index
when extra straight strands are inserted. -/
theorem reduction_project_marker (red : Reduction rows diagram circles) {v : Vertex}
    (hv : v ∈ closedVertices k rows.length) {r : Nat} (marker : red.project v = (r,k+1)) :
    (emb.reduction red).project (v.1,emb.column v.2) = (r,n+1) := by
  change emb.project red (emb.liftVertex v) = _
  rw [emb.project_lift red v hv, marker]
  simp [liftOutput]

/-- An unoccupied column contracts to its top boundary until the bottom row. -/
theorem reduction_project_unoccupied (red : Reduction rows diagram circles) (r c : Nat)
    (missing : ∀ i ≤ k, emb.column i ≠ c) :
    (emb.reduction red).project (r,c) = (if r = rows.length then 1 else 0,c) := by
  have absent : ¬ emb.active c := by rintro ⟨i,hi,eq⟩; exact missing i hi eq
  change emb.project red (r,c) = _
  by_cases last : r = rows.length <;> simp [project, absent, last]

end Embedding
end Jones.SmoothingBlockReduction
