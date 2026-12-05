import Proofs.GraphComponentProjection
import Proofs.ResolutionComponents
import Init.Data.List.Nat.Range

/-!
# Replacing a smoothing block in a closed braid

An open block reduces to edges on its two boundary rows and a list
of isolated vertices for interior circles. A projection certifying
that reduction extends over any suffix of the braid.
-/

namespace Jones.SmoothingBlockReduction

open ComponentGraph ResolutionComponents
open DirectedCutComponents (graphComponentCount)

abbrev Rows (n : Nat) := List (Fin n × Routing)

/-- Edges for an open sequence of rows starting at a specified height. -/
def openEdges (first : Nat) (rows : Rows n) : List Edge :=
  (rows.zipIdx first).flatMap fun ((i, route), r) => rowEdges r i route

theorem openEdges_append (r : Nat) (left right : Rows n) :
    openEdges r (left ++ right) = openEdges r left ++ openEdges (r + left.length) right := by
  simp [openEdges, List.zipIdx_append]

private theorem openEdges_cons (r : Nat) (first : Fin n × Routing) (rest : Rows n) :
    openEdges r (first :: rest) = rowEdges r first.1 first.2 ++ openEdges (r + 1) rest := rfl

theorem rowEdge_bounds (r : Nat) (i : Fin n) (route : Routing) (e : Edge)
    (h : e ∈ rowEdges r i route) :
    (r ≤ e.1.1 ∧ e.1.1 ≤ r+1 ∧ e.1.2 ≤ n) ∧ (r ≤ e.2.1 ∧ e.2.1 ≤ r+1 ∧ e.2.2 ≤ n) := by
  have hi := i.isLt
  simp only [rowEdges, List.mem_append] at h
  rcases h with hp | ho
  · cases route <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl <;> (try dsimp) <;> omega
  · obtain ⟨col,hc,rfl⟩ := List.mem_map.mp ho
    have hc' := List.mem_range.mp (List.mem_filter.mp hc).1
    dsimp
    omega

theorem openEdges_valid (rows : Rows n) (e : Edge) (h : e ∈ openEdges 0 rows) :
    e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length := by
  obtain ⟨⟨⟨i, route⟩, r⟩, hr, hm⟩ := List.mem_flatMap.mp h
  have lt := (List.mem_zipIdx' hr).1
  obtain ⟨hl, hh⟩ := rowEdge_bounds r i route e hm
  exact ⟨mem_closedVertices.mpr ⟨by omega, hl.2.2⟩,
    mem_closedVertices.mpr ⟨by omega, hh.2.2⟩⟩

def closeEdges (n r : Nat) : List Edge :=
  (List.range (n+1)).map fun c => ((r,c),(0,c))

private theorem closedEdges_append (left right : Rows n) :
    closedEdges (left ++ right) =
      (openEdges 0 left ++ openEdges left.length right) ++ closeEdges n (left.length + right.length) := by
  change openEdges 0 (left ++ right) ++ closeEdges n (left ++ right).length = _
  rw [openEdges_append, List.length_append, Nat.zero_add]

/-- Attaching a suffix and closing the braid retains every path in its prefix. -/
theorem prefix_connected (left right : Rows n) {x y : Vertex} (h : Connected (openEdges 0 left) x y) :
    Connected (closedEdges (left ++ right)) x y := by
  rw [closedEdges_append]
  exact h.map id _ _ (fun _ he => .edge (List.mem_append_left _ (List.mem_append_left _ he)))

/-- One isolated marker per internal circle, outside the strand columns. -/
def circleVertices (n circles : Nat) : List Vertex :=
  (List.range circles).map fun i => (i, n+1)

theorem circleVertex_column {n circles : Nat} {v : Vertex} (h : v ∈ circleVertices n circles) :
    v.2 = n + 1 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem circleVertices_nodup (n circles : Nat) : (circleVertices n circles).Nodup := by
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp (by simp)

theorem reducedVertices_nodup (n r circles : Nat) :
    (closedVertices n r ++ circleVertices n circles).Nodup := by
  refine List.nodup_append.mpr ⟨closedVertices_nodup _ _, circleVertices_nodup _ _, ?_⟩
  intro x hx y hy same
  have low := (mem_closedVertices.mp hx).2
  have high := circleVertex_column hy
  rw [same] at low
  omega

/-- A reduction of an open smoothing block fixing each boundary endpoint.
The last boundary is renamed to row one. All other retained vertices
are the isolated markers for circles. -/
structure Reduction (rows : Rows n) (diagram : List Edge) (circles : Nat) where
  height_pos : 0 < rows.length
  project : Vertex → Vertex
  top (c : Nat) (hc : c ≤ n) : project (0,c) = (0,c)
  bottom (c : Nat) (hc : c ≤ n) : project (rows.length,c) = (1,c)
  diagram_valid : ∀ e ∈ diagram, e.1 ∈ closedVertices n 1 ∧ e.2 ∈ closedVertices n 1
  vertices : ∀ v ∈ closedVertices n rows.length, project v ∈ closedVertices n 1 ++ circleVertices n circles
  onto : ∀ v ∈ closedVertices n 1 ++ circleVertices n circles,
    ∃ x ∈ closedVertices n rows.length, project x = v
  fiber : ∀ x ∈ closedVertices n rows.length, ∀ y ∈ closedVertices n rows.length,
    project x = project y → Connected (openEdges 0 rows) x y
  edges : ∀ e ∈ openEdges 0 rows, Connected diagram (project e.1) (project e.2)
  lifts : ∀ e ∈ diagram, ∃ x ∈ closedVertices n rows.length, ∃ y ∈ closedVertices n rows.length,
    project x = e.1 ∧ project y = e.2 ∧ Connected (openEdges 0 rows) x y

namespace Reduction

variable {rows : Rows n} {diagram : List Edge} {circles : Nat}
variable (red : Reduction rows diagram circles)

def extended (v : Vertex) : Vertex :=
  if v.1 ≤ rows.length then red.project v else (v.1 - rows.length + 1, v.2)

private theorem extended_early (v : Vertex) (hv : v.1 ≤ rows.length) : red.extended v = red.project v := by
  simp [extended, hv]

theorem extended_late (r c : Nat) (hr : rows.length ≤ r) (hc : c ≤ n) :
    red.extended (r,c) = (r - rows.length + 1,c) := by
  by_cases same : r = rows.length
  · subst r
    simp [extended, red.bottom _ hc]
  · have high : ¬ r ≤ rows.length := by omega
    simp [extended, high]

theorem extended_vertices (tail : Rows n) (v : Vertex)
    (hv : v ∈ closedVertices n (rows.length + tail.length)) :
    red.extended v ∈ closedVertices n (1 + tail.length) ++ circleVertices n circles := by
  obtain ⟨r,c⟩ := v
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  change r ≤ rows.length + tail.length at hr
  by_cases early : r ≤ rows.length
  · rw [red.extended_early _ early]
    rcases List.mem_append.mp (red.vertices _ (mem_closedVertices.mpr ⟨early,hc⟩)) with inner | marker
    · obtain ⟨hb,hc⟩ := mem_closedVertices.mp inner
      exact List.mem_append_left _ (mem_closedVertices.mpr ⟨by omega,hc⟩)
    · exact List.mem_append_right _ marker
  · rw [red.extended_late r c (by omega) hc]
    exact List.mem_append_left _ (mem_closedVertices.mpr ⟨by dsimp; omega,hc⟩)

theorem extended_onto (tail : Rows n) (v : Vertex)
    (hv : v ∈ closedVertices n (1 + tail.length) ++ circleVertices n circles) :
    ∃ u ∈ closedVertices n (rows.length + tail.length), red.extended u = v := by
  have early (hy : v ∈ closedVertices n 1 ++ circleVertices n circles) :
      ∃ u ∈ closedVertices n (rows.length + tail.length), red.extended u = v := by
    obtain ⟨u, hu, eq⟩ := red.onto _ hy
    obtain ⟨hr,hc⟩ := mem_closedVertices.mp hu
    exact ⟨u, mem_closedVertices.mpr ⟨by omega,hc⟩, (red.extended_early u hr).trans eq⟩
  rcases List.mem_append.mp hv with grid | marker
  · obtain ⟨r,c⟩ := v
    obtain ⟨hr,hc⟩ := mem_closedVertices.mp grid
    by_cases first : r ≤ 1
    · exact early (List.mem_append_left _ (mem_closedVertices.mpr ⟨first,hc⟩))
    · have hpos := red.height_pos
      let source := r + rows.length - 1
      refine ⟨(source,c), mem_closedVertices.mpr ⟨?_,hc⟩, ?_⟩
      · change source ≤ rows.length + tail.length
        dsimp [source]
        change r ≤ 1 + tail.length at hr
        omega
      · rw [red.extended_late source c (by dsimp [source]; omega) hc]
        congr 1
        dsimp [source]
        omega
  · exact early (List.mem_append_right _ marker)

private theorem connected_left (left right : List Edge) {x y : Vertex}
    (path : Connected left x y) : Connected (left ++ right) x y :=
  path.map id _ _ (fun _ h => .edge (List.mem_append_left _ h))

private theorem image_early_bounds (v : Vertex) (hv : v ∈ closedVertices n rows.length) :
    (red.project v).1 ≤ 1 ∨ (red.project v).2 = n+1 := by
  rcases List.mem_append.mp (red.vertices v hv) with grid | marker
  · exact .inl (mem_closedVertices.mp grid).1
  · exact .inr (circleVertex_column marker)

private theorem extended_fiber (tail : Rows n) (x y : Vertex)
    (hx : x ∈ closedVertices n (rows.length + tail.length))
    (hy : y ∈ closedVertices n (rows.length + tail.length))
    (eq : red.extended x = red.extended y) :
    Connected (closedEdges (rows ++ tail)) x y := by
  rw [closedEdges_append]
  obtain ⟨xr,xc⟩ := x
  obtain ⟨yr,yc⟩ := y
  have ha := (mem_closedVertices.mp hx).2
  have hb := (mem_closedVertices.mp hy).2
  by_cases earlyX : xr ≤ rows.length <;> by_cases earlyY : yr ≤ rows.length
  · rw [red.extended_early _ earlyX, red.extended_early _ earlyY] at eq
    exact connected_left _ _ (connected_left _ _ (red.fiber _
      (mem_closedVertices.mpr ⟨earlyX,ha⟩) _ (mem_closedVertices.mpr ⟨earlyY,hb⟩) eq))
  · have bound := red.image_early_bounds _ (mem_closedVertices.mpr ⟨earlyX,ha⟩)
    rw [red.extended_early _ earlyX, red.extended_late _ _ (by omega) hb] at eq
    rw [eq] at bound
    change yc ≤ n at hb
    change yr - rows.length + 1 ≤ 1 ∨ yc = n + 1 at bound
    omega
  · have bound := red.image_early_bounds _ (mem_closedVertices.mpr ⟨earlyY,hb⟩)
    rw [red.extended_late _ _ (by omega) ha, red.extended_early _ earlyY] at eq
    rw [← eq] at bound
    change xc ≤ n at ha
    change xr - rows.length + 1 ≤ 1 ∨ xc = n + 1 at bound
    omega
  · rw [red.extended_late _ _ (by omega) ha, red.extended_late _ _ (by omega) hb] at eq
    have ⟨hr,hc⟩ := Prod.mk.inj eq
    have r : xr = yr := by omega
    change xc = yc at hc
    rw [r,hc]
    exact .refl _

private def mapEdge (f : Vertex → Vertex) (e : Edge) : Edge := (f e.1,f e.2)

private theorem extended_rowEdges (r : Nat) (hr : rows.length ≤ r) (i : Fin n) (route : Routing) :
    (rowEdges r i route).map (mapEdge red.extended) = rowEdges (r - rows.length + 1) i route := by
  let next := r - rows.length + 1
  have hr' : r + 1 - rows.length + 1 = next + 1 := by dsimp [next]; omega
  have start (c : Nat) (hc : c ≤ n) : red.extended (r,c) = (next,c) :=
    red.extended_late r c hr hc
  have finish (c : Nat) (hc : c ≤ n) : red.extended (r+1,c) = (next+1,c) := by
    rw [red.extended_late _ _ (by omega) hc, hr']
  have hi := i.isLt
  have lo : i.val ≤ n := by omega
  have high : i.val+1 ≤ n := by omega
  have other :
      (((List.range (n+1)).filter fun c => c != i.val && c != i.val+1).map
        (fun c => ((r,c),(r+1,c)))).map (mapEdge red.extended) =
      ((List.range (n+1)).filter fun c => c != i.val && c != i.val+1).map
        (fun c => ((next,c),(next+1,c))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    have h := List.mem_range.mp (List.mem_filter.mp hc).1
    simp [mapEdge, start c (by omega), finish c (by omega)]
  cases route <;> simp only [rowEdges, List.map_append, other, List.map_cons, List.map_nil,
    mapEdge, start _ lo, start _ high, finish _ lo, finish _ high] <;> rfl

private theorem extended_openEdges (tail : Rows n) (start : Nat) :
    (openEdges (rows.length + start) tail).map (mapEdge red.extended) = openEdges (1 + start) tail := by
  induction tail generalizing start with
  | nil => rfl
  | cons row tail ih =>
    rw [openEdges_cons, openEdges_cons, List.map_append, red.extended_rowEdges _ (by omega)]
    rw [show rows.length + start + 1 = rows.length + (start + 1) by omega,
      show 1 + start + 1 = 1 + (start + 1) by omega, ih]
    simp [Nat.add_comm]

private theorem extended_closeEdges (tail : Rows n) :
    (closeEdges n (rows.length + tail.length)).map (mapEdge red.extended) = closeEdges n (1+tail.length) := by
  simp only [closeEdges, List.map_map]
  apply List.map_congr_left
  intro c hc
  have h := List.mem_range.mp hc
  simp [mapEdge, red.extended_late (rows.length + tail.length) c (by omega) (by omega : c ≤ n),
    red.extended_early (0,c) (Nat.zero_le _), red.top c (by omega),
    Nat.add_comm]

/-- The suffix and the closure arcs after renumbering the cut. -/
def contextEdges (tail : Rows n) : List Edge :=
  openEdges 1 tail ++ closeEdges n (1 + tail.length)

private theorem extended_context (tail : Rows n) :
    ((openEdges rows.length tail ++ closeEdges n (rows.length + tail.length)).map
      (mapEdge red.extended)) = contextEdges tail := by
  rw [contextEdges, List.map_append, red.extended_closeEdges]
  simpa only [Nat.add_zero] using congrArg (· ++ closeEdges n (1 + tail.length)) (red.extended_openEdges tail 0)

theorem extended_top (c : Nat) (hc : c ≤ n) : red.extended (0,c) = (0,c) :=
  (red.extended_early _ (Nat.zero_le _)).trans (red.top c hc)

private theorem closed_valid (tail : Rows n) (e : Edge) (he : e ∈ closedEdges (rows ++ tail)) :
    e.1 ∈ closedVertices n (rows.length + tail.length) ∧
      e.2 ∈ closedVertices n (rows.length + tail.length) := by
  simpa only [List.length_append] using closedEdges_endpoints he

private theorem context_in_source (tail : Rows n) (e : Edge)
    (hm : e ∈ openEdges rows.length tail ++ closeEdges n (rows.length + tail.length)) :
    e ∈ closedEdges (rows ++ tail) := by
  rw [closedEdges_append, List.append_assoc]
  exact List.mem_append_right _ hm

include red in
theorem extended_valid (tail : Rows n) (e : Edge) (he : e ∈ diagram ++ contextEdges tail) :
    e.1 ∈ closedVertices n (1+tail.length) ++ circleVertices n circles ∧
      e.2 ∈ closedVertices n (1+tail.length) ++ circleVertices n circles := by
  rcases List.mem_append.mp he with blockEdge | context
  · obtain ⟨hx,hy⟩ := red.diagram_valid e blockEdge
    have includeVertex (v : Vertex) (hv : v ∈ closedVertices n 1) :
        v ∈ closedVertices n (1 + tail.length) ++ circleVertices n circles := by
      obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
      exact List.mem_append_left _ (mem_closedVertices.mpr ⟨by omega,hc⟩)
    exact ⟨includeVertex _ hx,includeVertex _ hy⟩
  · rw [← red.extended_context tail] at context
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp context
    obtain ⟨hx,hy⟩ := closed_valid tail _ (context_in_source tail f hf)
    exact ⟨red.extended_vertices tail _ hx,red.extended_vertices tail _ hy⟩

private theorem extended_edges (tail : Rows n) (e : Edge) (he : e ∈ closedEdges (rows ++ tail)) :
    Connected (diagram ++ contextEdges tail) (red.extended e.1) (red.extended e.2) := by
  rw [closedEdges_append, List.append_assoc] at he
  rcases List.mem_append.mp he with blockEdge | context
  · obtain ⟨hx,hy⟩ := openEdges_valid rows e blockEdge
    rw [red.extended_early _ (mem_closedVertices.mp hx).1, red.extended_early _ (mem_closedVertices.mp hy).1]
    exact connected_left _ _ (red.edges e blockEdge)
  · have h := List.mem_map_of_mem (f := mapEdge red.extended) context
    rw [red.extended_context tail] at h
    exact .edge (List.mem_append_right _ h)

private theorem extended_lifts (tail : Rows n) (e : Edge) (he : e ∈ diagram ++ contextEdges tail) :
    ∃ x ∈ closedVertices n (rows.length + tail.length), ∃ y ∈ closedVertices n (rows.length + tail.length),
      red.extended x = e.1 ∧ red.extended y = e.2 ∧ Connected (closedEdges (rows ++ tail)) x y := by
  rcases List.mem_append.mp he with blockEdge | context
  · obtain ⟨x,hx,y,hy,eqx,eqy,path⟩ := red.lifts e blockEdge
    obtain ⟨rx,cx⟩ := mem_closedVertices.mp hx
    obtain ⟨ry,cy⟩ := mem_closedVertices.mp hy
    refine ⟨x, mem_closedVertices.mpr ⟨by omega,cx⟩,
      y, mem_closedVertices.mpr ⟨by omega,cy⟩,
      (red.extended_early x rx).trans eqx, (red.extended_early y ry).trans eqy, ?_⟩
    rw [closedEdges_append]
    exact connected_left _ _ (connected_left _ _ path)
  · rw [← red.extended_context tail] at context
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp context
    obtain ⟨hx,hy⟩ := closed_valid tail _ (context_in_source tail f hf)
    exact ⟨f.1,hx,f.2,hy,rfl,rfl,.edge (context_in_source tail f hf)⟩

/-- The prefix projection identifies connectivity after any suffix is attached. -/
theorem extended_connected_iff (tail : Rows n) {x y : Vertex}
    (hx : x ∈ closedVertices n (rows.length + tail.length)) (hy : y ∈ closedVertices n (rows.length + tail.length)) :
    Connected (closedEdges (rows ++ tail)) x y ↔ Connected (diagram ++ contextEdges tail) (red.extended x) (red.extended y) :=
  ⟨fun path => path.map red.extended _ _ (red.extended_edges tail),
    connected_of_projected _ _ _ _ red.extended (red.extended_valid tail) (red.extended_vertices tail)
      (red.extended_onto tail) (fun x hx y hy => red.extended_fiber tail x y hx hy) (red.extended_lifts tail) hx hy⟩

include red in
/-- The count of the closed resolution with this prefix equals the count
after contracting the prefix to its boundary diagram and circle markers. -/
theorem componentCount_eq_reduced (tail : Rows n) :
    componentCount (rows ++ tail) =
      graphComponentCount (closedVertices n (1 + tail.length) ++ circleVertices n circles)
        (diagram ++ contextEdges tail) := by
  rw [← closedComponents_length, closedComponents, List.length_append]
  exact graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _) (reducedVertices_nodup _ _ _)
    (closed_valid tail) (red.extended_valid tail) red.extended (red.extended_vertices tail)
    (red.extended_onto tail) (fun x hx y hy => red.extended_fiber tail x y hx hy)
    (red.extended_edges tail) (red.extended_lifts tail)

end Reduction

/-- Isolated vertices stay in their singleton blocks during the edge fold. -/
theorem fold_append_isolated (edges : List Edge) (cs : Components) (isolated : List Vertex)
    (miss : ∀ e ∈ edges, e.1 ∉ isolated ∧ e.2 ∉ isolated) :
    edges.foldl joinComponents (cs ++ singletons isolated) =
      edges.foldl joinComponents cs ++ singletons isolated := by
  induction edges generalizing cs with
  | nil => rfl
  | cons e edges ih =>
    obtain ⟨left,right⟩ := miss e List.mem_cons_self
    let incident (b : List Vertex) : Bool := b.contains e.1 || b.contains e.2
    have empty : (singletons isolated).filter incident = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      simp [incident, List.contains_eq_mem, show e.1 ≠ v from fun eq => left (eq ▸ hv),
        show e.2 ≠ v from fun eq => right (eq ▸ hv)]
    have full : (singletons isolated).filter (not ∘ incident) = singletons isolated := by
      apply List.filter_eq_self.mpr
      intro c hc
      have h := List.filter_eq_nil_iff.mp empty c hc
      cases q : incident c
      · simp [q]
      · exact (h q).elim
    have join : joinComponents (cs ++ singletons isolated) e =
        joinComponents cs e ++ singletons isolated := by
      unfold joinComponents
      rw [List.partition_eq_filter_filter, List.partition_eq_filter_filter]
      change (List.filter incident (cs ++ singletons isolated)).flatten ::
        List.filter (not ∘ incident) (cs ++ singletons isolated) =
          ((List.filter incident cs).flatten :: List.filter (not ∘ incident) cs) ++ singletons isolated
      simp [List.filter_append, empty, full]
    rw [List.foldl_cons, List.foldl_cons, join, ih _ (fun e he => miss e (List.mem_cons_of_mem _ he))]

/-- The diagram and the suffix joined along their common boundaries. -/
def diagramCount (diagram : List Edge) (tail : Rows n) : Nat :=
  graphComponentCount (closedVertices n (1+tail.length)) (diagram ++ Reduction.contextEdges tail)

/-- Each isolated circle of the open block contributes one to the
number of circles after the suffix is attached. -/
theorem Reduction.componentCount_eq {rows : Rows n} {diagram : List Edge} {circles : Nat}
    (red : Reduction rows diagram circles) (tail : Rows n) :
    componentCount (rows ++ tail) = diagramCount diagram tail + circles := by
  rw [red.componentCount_eq_reduced, graphComponentCount, singletons, List.map_append]
  change ((diagram ++ Reduction.contextEdges tail).foldl joinComponents
    (singletons (closedVertices n (1+tail.length)) ++ singletons (circleVertices n circles))).length = _
  rw [fold_append_isolated]
  · simp [diagramCount, graphComponentCount, singletons, circleVertices]
  · intro e he
    have endpoints : e.1.2 ≤ n ∧ e.2.2 ≤ n := by
      rcases List.mem_append.mp he with here | there
      · obtain ⟨hx,hy⟩ := red.diagram_valid e here
        exact ⟨(mem_closedVertices.mp hx).2,(mem_closedVertices.mp hy).2⟩
      · rcases List.mem_append.mp there with inner | close
        · obtain ⟨⟨⟨i,route⟩,r⟩,_,hr⟩ := List.mem_flatMap.mp inner
          have ⟨hx,hy⟩ := rowEdge_bounds r i route _ hr
          exact ⟨hx.2.2,hy.2.2⟩
        · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp close
          have le := Nat.le_of_lt_succ (List.mem_range.mp hc)
          exact ⟨le,le⟩
    exact ⟨fun h => by have := circleVertex_column h; omega,
      fun h => by have := circleVertex_column h; omega⟩

end Jones.SmoothingBlockReduction
