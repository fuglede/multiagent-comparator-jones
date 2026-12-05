import Proofs.RibbonCylinder

/-!
# Closed braid smoothings in the cylindrical ribbon grid

Each old row becomes three grid steps. Cap and cup lie on the two
internal levels of their tile. The ribbon saddle uses the unused
short edge between the two smoothing arcs.
-/

namespace Jones.RibbonGraph.SmoothingEmbedding

open ComponentGraph DirectedCutComponents ResolutionComponents
open SmoothingOrientation (SmoothRow toRouting nextRow)
open Cylinder (dart point direction darts rotation downBand rightBand)

abbrev Rows (n : Nat) := List (SmoothRow n)

def capIndex (rows : Rows n) (r : Nat) : Option Nat :=
  match rows[r]? with
  | some (i,true) => some i.val
  | _ => none

def capColumn (rows : Rows n) (r c : Nat) : Bool :=
  match capIndex rows r with
  | some i => c == i || c == i+1
  | none => false

def keepDown (rows : Rows n) (p : Vertex) : Bool :=
  !(p.1 % 3 == 1 && capColumn rows (p.1/3) p.2)

def keepRight (rows : Rows n) (p : Vertex) : Bool :=
  (p.1 % 3 != 0) && capIndex rows (p.1/3) == some p.2

def keepBand (rows : Rows n) (e : Edge) : Bool :=
  if direction e.1 = 1 then keepDown rows (point e.1) else keepRight rows (point e.1)

def smoothingBands (rows : Rows n) : List Edge :=
  (Cylinder.bands n (3*rows.length)).filter (keepBand rows)

/-- This short band joins the two paths of the old smoothing in the tile. -/
def saddleBand (rows : Rows n) (r : Fin rows.length) : Edge :=
  let p := (3*r.val+1,rows[r.val].1.val)
  if rows[r.val].2 then downBand (3*rows.length) p else rightBand p

def smoothingGraph (rows : Rows n) : List Edge :=
  (rotation n (3*rows.length)).graphEdges (smoothingBands rows)

/-- Collapse the first and last steps of each tile. -/
def collapse (p : Vertex) : Vertex := ((p.1+1)/3,p.2)

/-- Project a ribbon dart all the way to the old closure. -/
def project (a : Vertex) : Vertex := collapse (point a)

/-- Choose the east dart at the old row boundary. -/
def lift (p : Vertex) : Vertex := dart (3*p.1,p.2) 0

@[simp] theorem project_lift (p : Vertex) : project (lift p) = p := by
  apply Prod.ext
  · simp [project, lift, collapse]
    omega
  · simp [project, lift, collapse]

@[simp] theorem project_dart (p : Vertex) {dir : Nat} (lt : dir < 4) :
    project (dart p dir) = collapse p := by simp [project, lt]

private theorem mod3_tile_zero (r : Nat) : (3*r)%3 = 0 := by omega
private theorem mod3_tile_one (r : Nat) : (3*r+1)%3 = 1 := by omega
private theorem mod3_tile_two (r : Nat) : (3*r+2)%3 = 2 := by omega
private theorem div3_tile_one (r : Nat) : (3*r+1)/3 = r := by omega
private theorem div3_tile_two (r : Nat) : (3*r+2)/3 = r := by omega

private theorem capIndex_row {rows : Rows n} {r : Nat} (hr : r < rows.length) :
    capIndex rows r = if rows[r].2 then some rows[r].1.val else none := by
  rw [capIndex, List.getElem?_eq_getElem hr]
  cases h : rows[r] with
  | mk i cap => cases cap <;> rfl

private theorem keep_downBand (rows : Rows n) (p : Vertex) :
    keepBand rows (downBand (3*rows.length) p) = keepDown rows p := by simp [keepBand, downBand]

private theorem keep_rightBand (rows : Rows n) (p : Vertex) :
    keepBand rows (rightBand p) = keepRight rows p := by simp [keepBand, rightBand]

private theorem mem_smoothing_down {rows : Rows n} {r c : Nat}
    (hr : r ≤ 3*rows.length) (hc : c ≤ n) (keep : keepDown rows (r,c) = true) :
    downBand (3*rows.length) (r,c) ∈ smoothingBands rows :=
  List.mem_filter.mpr ⟨Cylinder.mem_bands.mpr (.inl
    ⟨(r,c),mem_closedVertices.mpr ⟨hr,hc⟩,rfl⟩), by rwa [keep_downBand]⟩

private theorem mem_smoothing_right {rows : Rows n} {r c : Nat}
    (hr : r ≤ 3*rows.length) (hc : c < n) (keep : keepRight rows (r,c) = true) :
    rightBand (r,c) ∈ smoothingBands rows :=
  List.mem_filter.mpr ⟨Cylinder.mem_bands.mpr (.inr
    ⟨(r,c),Cylinder.mem_cells.mpr ⟨hr,hc⟩,rfl⟩), by rwa [keep_rightBand]⟩

theorem smoothingBands_sublist (rows : Rows n) :
    (smoothingBands rows).Sublist (Cylinder.bands n (3*rows.length)) := List.filter_sublist

theorem saddleBand_mem (rows : Rows n) (r : Fin rows.length) :
    saddleBand rows r ∈ Cylinder.bands n (3*rows.length) := by
  have row := r.isLt
  have col := rows[r.val].1.isLt
  cases h : rows[r.val].2
  · exact Cylinder.mem_bands.mpr (.inr ⟨(3*r.val+1,rows[r.val].1.val), Cylinder.mem_cells.mpr ⟨by omega,col⟩,
      by simp [saddleBand,h]⟩)
  · exact Cylinder.mem_bands.mpr (.inl ⟨(3*r.val+1,rows[r.val].1.val), mem_closedVertices.mpr ⟨by omega,Nat.le_of_lt col⟩,
      by simp [saddleBand,h]⟩)

theorem saddleBand_not_smoothing (rows : Rows n) (r : Fin rows.length) :
    saddleBand rows r ∉ smoothingBands rows := by
  intro mem
  have keep := (List.mem_filter.mp mem).2
  have cap := capIndex_row r.isLt
  cases h : rows[r.val].2
  · simp [saddleBand,h,keep_rightBand,keepRight,mod3_tile_one,div3_tile_one,cap] at keep
  · simp [saddleBand,h,keep_downBand,keepDown,capColumn,mod3_tile_one,div3_tile_one,cap] at keep

private theorem saddleBand_row (rows : Rows n) (r : Fin rows.length) :
    (saddleBand rows r).1.1 = 3*r.val+1 := by
  cases h : rows[r.val].2 <;> simp [saddleBand,h,downBand,rightBand,dart]

theorem saddleBand_injective (rows : Rows n) : Function.Injective (saddleBand rows) := by
  intro a b eq
  have row := congrArg (fun e : Edge => e.1.1) eq
  simp only [saddleBand_row] at row
  exact Fin.ext (by omega)

theorem embedded_matching {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup) :
    let extra := selected.map (saddleBand rows)
    Matching (rotation n (3*rows.length)) (extra ++ smoothingBands rows) ∧
      (rotation n (3*rows.length)).deficit (extra ++ smoothingBands rows) = 0 := by
  let extra := selected.map (saddleBand rows)
  have old := smoothingBands_sublist rows
  have ndExtra : extra.Nodup :=
    List.pairwise_map.mpr (nd.imp (fun ne eq => ne (saddleBand_injective rows eq)))
  apply Cylinder.subgraph_of_subset
  · refine List.nodup_append.mpr ⟨ndExtra,old.nodup (Cylinder.bands_nodup _ _),?_⟩
    intro e he f hf eq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    exact saddleBand_not_smoothing rows r (eq ▸ hf)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
      exact saddleBand_mem rows r
    · exact old.subset he

abbrev routed (rows : Rows n) := rows.map toRouting

private theorem rowEdge_mem_closed {rows : Rows n} {r : Nat} (hr : r < rows.length) {e : Edge}
    (mem : e ∈ rowEdges r rows[r].1 (toRouting rows[r]).2) : e ∈ closedEdges (routed rows) := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨(toRouting rows[r],r),?_,mem⟩
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  rw [List.getElem?_map, List.getElem?_eq_getElem hr]
  rfl

private theorem closureEdge_mem {rows : Rows n} {c : Nat} (col : c ≤ n) :
    ((rows.length,c),(0,c)) ∈ closedEdges (routed rows) := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),by simp [routed]⟩

private theorem verticalEdge_mem {rows : Rows n} {r c : Nat} (row : r < rows.length) (col : c ≤ n)
    (openCol : capColumn rows r c = false) : ((r,c),(r+1,c)) ∈ closedEdges (routed rows) := by
  apply rowEdge_mem_closed row
  have cap := capIndex_row row
  by_cases left : c = rows[r].1.val
  · have uncapped : rows[r].2 = false := by cases h : rows[r].2 <;> simp_all [capColumn]
    simp [toRouting, uncapped, rowEdges, left]
  by_cases right : c = rows[r].1.val+1
  · have uncapped : rows[r].2 = false := by cases h : rows[r].2 <;> simp_all [capColumn]
    simp [toRouting, uncapped, rowEdges, right]
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [left,right]⟩,rfl⟩

private theorem horizontalEdge_mem {rows : Rows n} {r c : Nat} (row : r < rows.length)
    (cap : capIndex rows r = some c) :
    ((r,c),(r,c+1)) ∈ closedEdges (routed rows) ∧ ((r+1,c),(r+1,c+1)) ∈ closedEdges (routed rows) := by
  have spec := capIndex_row row
  cases h : rows[r].2
  · simp [spec,h] at cap
  · have eq : rows[r].1.val = c := by simpa [spec,h] using cap
    exact ⟨rowEdge_mem_closed row (by simp [toRouting,h,rowEdges,eq]),
      rowEdge_mem_closed row (by simp [toRouting,h,rowEdges,eq])⟩

private theorem project_down {rows : Rows n} {r c : Nat}
    (row : r ≤ 3*rows.length) (col : c ≤ n) (keep : keepDown rows (r,c) = true) :
    let e := downBand (3*rows.length) (r,c)
    Connected (closedEdges (routed rows)) (project e.1) (project e.2) := by
  simp only [downBand, project_dart _ (by decide : 1 < 4), project_dart _ (by decide : 3 < 4)]
  by_cases last : r = 3*rows.length
  · have wrap : nextRow (3*rows.length) r = 0 := by simp [nextRow,last]
    have top : (r+1)/3 = rows.length := by omega
    simpa [collapse,wrap,top] using (Connected.edge (closureEdge_mem (rows := rows) col))
  have before : r < 3*rows.length := by omega
  have step : nextRow (3*rows.length) r = r+1 := by simp [nextRow,before]
  rw [step]
  by_cases middle : r%3=1
  · have j : r/3 < rows.length := by omega
    have top : (r+1)/3 = r/3 := by omega
    have bottom : (r+1+1)/3 = r/3+1 := by omega
    have openCol : capColumn rows (r/3) c = false := by simpa [keepDown,middle] using keep
    simpa [collapse,top,bottom] using (Connected.edge (verticalEdge_mem j col openCol))
  · have same : (r+1)/3 = (r+1+1)/3 := by omega
    rw [show collapse (r,c) = collapse (r+1,c) by simp [collapse,same]]
    exact .refl _

private theorem project_right {rows : Rows n} {r c : Nat}
    (row : r ≤ 3*rows.length) (keep : keepRight rows (r,c) = true) :
    let e := rightBand (r,c)
    Connected (closedEdges (routed rows)) (project e.1) (project e.2) := by
  have used : r%3 ≠ 0 ∧ capIndex rows (r/3) = some c := by simpa [keepRight] using keep
  have j : r/3 < rows.length := by omega
  obtain ⟨cap,cup⟩ := horizontalEdge_mem j used.2
  simp only [rightBand, project_dart _ (by decide : 0 < 4), project_dart _ (by decide : 2 < 4)]
  by_cases top : r%3=1
  · have level : (r+1)/3 = r/3 := by omega
    simpa [collapse,level] using (Connected.edge cap)
  · have level : (r+1)/3 = r/3+1 := by omega
    simpa [collapse,level] using (Connected.edge cup)

private theorem project_edge {rows : Rows n} {e : Edge} (he : e ∈ smoothingGraph rows) :
    Connected (closedEdges (routed rows)) (project e.1) (project e.2) := by
  rcases List.mem_append.mp he with around | along
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp around
    have same : project (Cylinder.turn x) = project x := by
      unfold Cylinder.turn
      exact project_dart _ (Nat.mod_lt _ (by decide))
    rw [show (rotation n (3*rows.length)).rotate x = Cylinder.turn x from rfl, same]
    exact .refl _
  · obtain ⟨raw,keep⟩ := List.mem_filter.mp along
    rcases Cylinder.mem_bands.mp raw with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · obtain ⟨row,col⟩ := mem_closedVertices.mp hp
      rw [keep_downBand] at keep
      exact project_down row col keep
    · obtain ⟨row,_⟩ := Cylinder.mem_cells.mp hp
      rw [keep_rightBand] at keep
      exact project_right row keep

theorem project_connected {rows : Rows n} {u v : Vertex} (h : Connected (smoothingGraph rows) u v) :
    Connected (closedEdges (routed rows)) (project u) (project v) :=
  h.map _ _ _ (fun _ => project_edge)

private theorem along_band {rows : Rows n} {e : Edge} (h : e ∈ smoothingBands rows) :
    Connected (smoothingGraph rows) e.1 e.2 := .edge (List.mem_append_right _ h)

private theorem turn_path {rows : Rows n} {r c k : Nat} (row : r ≤ 3*rows.length) (col : c ≤ n) (dir : k < 4) :
    Connected (smoothingGraph rows) (dart (r,c) 0) (dart (r,c) k) :=
  (Cylinder.rotate_path (p := (r,c)) row col dir).map id _ _ (fun _ h => .edge (List.mem_append_left _ h))

private theorem down_path {rows : Rows n} {r c : Nat}
    (row : r ≤ 3*rows.length) (col : c ≤ n) (keep : keepDown rows (r,c) = true) :
    Connected (smoothingGraph rows) (dart (r,c) 0) (dart (nextRow (3*rows.length) r,c) 0) := by
  have step := along_band (mem_smoothing_down row col keep)
  have next : nextRow (3*rows.length) r ≤ 3*rows.length := by
    unfold nextRow
    split <;> omega
  exact (turn_path row col (by decide : 1 < 4)).trans (step.trans (turn_path next col (by decide : 3 < 4)).symm)

private theorem right_path {rows : Rows n} {r c : Nat}
    (row : r ≤ 3*rows.length) (col : c < n) (keep : keepRight rows (r,c) = true) :
    Connected (smoothingGraph rows) (dart (r,c) 0) (dart (r,c+1) 0) := by
  have step := along_band (mem_smoothing_right row col keep)
  exact step.trans (turn_path row (by omega : c+1 ≤ n) (by decide : 2 < 4)).symm

private theorem down_step {rows : Rows n} {r c : Nat}
    (row : r < 3*rows.length) (col : c ≤ n) (keep : keepDown rows (r,c) = true) :
    Connected (smoothingGraph rows) (dart (r,c) 0) (dart (r+1,c) 0) := by
  simpa [nextRow,row] using down_path (Nat.le_of_lt row) col keep

private theorem down_outer {rows : Rows n} {r c : Nat} (phase : r%3 ≠ 1) :
    keepDown rows (r,c) = true := by simp [keepDown,phase]

private theorem collapsed_path {rows : Rows n} {r c : Nat} (row : r ≤ 3*rows.length) (col : c ≤ n) :
    Connected (smoothingGraph rows) (dart (r,c) 0) (lift (collapse (r,c))) := by
  by_cases first : r%3=0
  · have eq : 3*((r+1)/3) = r := by omega
    simpa [lift,collapse,eq] using (Connected.refl (edges := smoothingGraph rows) (dart (r,c) 0))
  by_cases second : r%3=1
  · have phase : (r-1)%3 ≠ 1 := by omega
    have path := down_step (rows := rows) (r := r-1) (c := c) (by omega) col (down_outer phase)
    have eq : 3*((r+1)/3) = r-1 := by omega
    have next : r-1+1 = r := by omega
    simpa [lift,collapse,eq,next] using path.symm
  · have phase : r%3 ≠ 1 := second
    have path := down_step (rows := rows) (r := r) (c := c) (by omega) col (down_outer phase)
    have eq : 3*((r+1)/3) = r+1 := by omega
    simpa [lift,collapse,eq] using path

theorem dart_to_lift {rows : Rows n} {a : Vertex} (ha : a ∈ darts n (3*rows.length)) :
    Connected (smoothingGraph rows) a (lift (project a)) := by
  obtain ⟨row,col⟩ := Cylinder.mem_darts.mp ha
  have step := turn_path (rows := rows) row col (Cylinder.direction_lt a)
  have rest := collapsed_path (rows := rows) row col
  change Connected (smoothingGraph rows) (dart (point a) 0) (dart (point a) (direction a)) at step
  rw [Cylinder.dart_point] at step
  exact step.symm.trans rest

private theorem lift_vertical {rows : Rows n} {r c : Nat} (row : r < rows.length) (col : c ≤ n)
    (openCol : capColumn rows r c = false) :
    Connected (smoothingGraph rows) (lift (r,c)) (lift (r+1,c)) := by
  have a := down_step (rows := rows) (r := 3*r) (by omega) col (down_outer (by rw [mod3_tile_zero]; decide))
  have b := down_step (rows := rows) (r := 3*r+1) (by omega) col
    (by simp [keepDown,mod3_tile_one,div3_tile_one,openCol])
  have d := down_step (rows := rows) (r := 3*r+2) (by omega) col (down_outer (by rw [mod3_tile_two]; decide))
  have path := a.trans (b.trans d)
  simpa [lift, show 3*(r+1) = 3*r+2+1 by omega] using path

private theorem lift_capCup {rows : Rows n} {r c : Nat} (row : r < rows.length) (col : c < n)
    (cap : capIndex rows r = some c) :
    Connected (smoothingGraph rows) (lift (r,c)) (lift (r,c+1)) ∧
      Connected (smoothingGraph rows) (lift (r+1,c)) (lift (r+1,c+1)) := by
  have a (k : Nat) (hk : k ≤ n) :=
    down_step (rows := rows) (r := 3*r) (by omega) hk (down_outer (by rw [mod3_tile_zero]; decide))
  have d (k : Nat) (hk : k ≤ n) :=
    down_step (rows := rows) (r := 3*r+2) (by omega) hk (down_outer (by rw [mod3_tile_two]; decide))
  have top := right_path (rows := rows) (r := 3*r+1) (by omega) col
    (by simp [keepRight,mod3_tile_one,div3_tile_one,cap])
  have bot := right_path (rows := rows) (r := 3*r+2) (by omega) col
    (by simp [keepRight,mod3_tile_two,div3_tile_two,cap])
  refine ⟨(a c (Nat.le_of_lt col)).trans (top.trans (a (c+1) (by omega)).symm), ?_⟩
  have path := (d c (Nat.le_of_lt col)).symm.trans (bot.trans (d (c+1) (by omega)))
  simpa [lift, show 3*(r+1) = 3*r+2+1 by omega] using path

private theorem lift_row_edge {rows : Rows n} {r : Nat} (row : r < rows.length) {e : Edge}
    (mem : e ∈ rowEdges r rows[r].1 (toRouting rows[r]).2) :
    Connected (smoothingGraph rows) (lift e.1) (lift e.2) := by
  have cap := capIndex_row row
  have col := rows[r].1.isLt
  simp only [rowEdges, List.mem_append] at mem
  rcases mem with active | others
  · cases h : rows[r].2
    · simp only [toRouting,h, Bool.false_eq_true, ite_false, List.mem_cons,
        List.not_mem_nil, or_false] at active
      rcases active with rfl | rfl
      · exact lift_vertical row (Nat.le_of_lt col) (by simp [capColumn,cap,h])
      · exact lift_vertical row (by omega) (by simp [capColumn,cap,h])
    · simp only [toRouting,h, ite_true, List.mem_cons, List.not_mem_nil, or_false] at active
      have paths := lift_capCup row col (by simp [cap,h])
      rcases active with rfl | rfl
      · exact paths.1
      · exact paths.2
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp others
    obtain ⟨bound,off⟩ := List.mem_filter.mp hc
    have le : c ≤ n := Nat.le_of_lt_succ (List.mem_range.mp bound)
    have away : c ≠ rows[r].1.val ∧ c ≠ rows[r].1.val+1 := by simpa using off
    exact lift_vertical row le (by cases h : rows[r].2 <;> simp [capColumn,cap,h,away.1,away.2])

private theorem lift_edge {rows : Rows n} {e : Edge} (he : e ∈ closedEdges (routed rows)) :
    Connected (smoothingGraph rows) (lift e.1) (lift e.2) := by
  rcases List.mem_append.mp he with tiles | seam
  · obtain ⟨⟨⟨i,route⟩,r⟩,indexed,mem⟩ := List.mem_flatMap.mp tiles
    have row : r < rows.length := by simpa using List.snd_lt_of_mem_zipIdx indexed
    have value := List.mk_mem_zipIdx_iff_getElem?.mp indexed
    rw [List.getElem?_map, List.getElem?_eq_getElem row] at value
    have eq : toRouting rows[r] = (i,route) := Option.some.inj value
    have idx : rows[r].1 = i := congrArg Prod.fst eq
    exact lift_row_edge row (by simpa only [idx, congrArg Prod.snd eq] using mem)
  · obtain ⟨c,bound,rfl⟩ := List.mem_map.mp seam
    have le : c ≤ n := Nat.le_of_lt_succ (List.mem_range.mp bound)
    have path := down_path (rows := rows) (r := 3*rows.length) (Nat.le_refl _) le
      (down_outer (by rw [mod3_tile_zero]; decide))
    simpa [lift,nextRow] using path

theorem lift_connected {rows : Rows n} {u v : Vertex} (h : Connected (closedEdges (routed rows)) u v) :
    Connected (smoothingGraph rows) (lift u) (lift v) :=
  h.map _ _ _ (fun _ => lift_edge)

theorem connected_iff {rows : Rows n} {u v : Vertex} (hu : u ∈ darts n (3*rows.length))
    (hv : v ∈ darts n (3*rows.length)) :
    Connected (smoothingGraph rows) u v ↔ Connected (closedEdges (routed rows)) (project u) (project v) := by
  refine ⟨project_connected, fun path => ?_⟩
  exact (dart_to_lift hu).trans ((lift_connected path).trans (dart_to_lift hv).symm)

private theorem projection_valid {rows : Rows n} {a : Vertex} (ha : a ∈ darts n (3*rows.length)) :
    project a ∈ closedVertices n rows.length := by
  obtain ⟨row,col⟩ := Cylinder.mem_darts.mp ha
  exact mem_closedVertices.mpr ⟨by unfold project collapse; omega,col⟩

private theorem lift_valid {rows : Rows n} {p : Vertex} (hp : p ∈ closedVertices n rows.length) :
    lift p ∈ darts n (3*rows.length) := by
  obtain ⟨row,col⟩ := mem_closedVertices.mp hp
  exact Cylinder.dart_mem (by omega) col (by decide)

private theorem smoothing_edge_valid {rows : Rows n} {e : Edge} (he : e ∈ smoothingGraph rows) :
    e.1 ∈ darts n (3*rows.length) ∧ e.2 ∈ darts n (3*rows.length) := by
  rcases List.mem_append.mp he with rot | raw
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp rot
    exact ⟨ha,(rotation n (3*rows.length)).permutes.mem_iff.mp (List.mem_map_of_mem ha)⟩
  · exact ((Cylinder.bands_matching n (3*rows.length)).sublist (smoothingBands_sublist rows)).ends e raw

/-- Subdividing the smoothing into ribbon grid paths preserves the number
of circles and all connections after collapsing the new vertices. -/
theorem smoothing_count (rows : Rows n) :
    (rotation n (3*rows.length)).componentCount (smoothingBands rows) = Jones.componentCount (routed rows) := by
  change graphComponentCount (darts n (3*rows.length)) (smoothingGraph rows) = _
  rw [← closedComponents_length]
  have dims : (routed rows).length = rows.length := List.length_map _
  change _ = graphComponentCount (closedVertices n (routed rows).length) (closedEdges (routed rows))
  rw [dims]
  apply graphComponentCount_eq_of_projection _ _ _ _ (rotation n (3*rows.length)).nodup
    (closedVertices_nodup _ _) (fun _ => smoothing_edge_valid)
    (fun e he => by simpa only [dims] using closedEdges_endpoints he) project
  · exact fun _ => projection_valid
  · intro p hp
    exact ⟨lift p,lift_valid hp,project_lift p⟩
  · intro u hu v hv eq
    exact (connected_iff hu hv).mpr (eq ▸ .refl _)
  · exact fun _ => project_edge
  · intro e he
    obtain ⟨left,right⟩ := closedEdges_endpoints he
    rw [dims] at left right
    exact ⟨lift e.1,lift_valid left,lift e.2,lift_valid right,project_lift _,project_lift _,
      lift_edge he⟩

/-- The selected band's two endpoints represent the two diagonal
corners of the original crossing tile in its unswitched graph. -/
theorem saddle_projects_diagonal (rows : Rows n) (r : Fin rows.length) :
    let i := rows[r.val].1.val
    let e := saddleBand rows r
    project e.1 = (r.val,i) ∧ Connected (closedEdges (routed rows)) (project e.2) (r.val+1,i+1) := by
  have row := r.isLt
  have col := rows[r.val].1.isLt
  have cap := capIndex_row row
  have top : (3*r.val+1+1)/3 = r.val := by omega
  have bot : (3*r.val+2+1)/3 = r.val+1 := by omega
  cases h : rows[r.val].2
  · have side := verticalEdge_mem (rows := rows) row (c := rows[r.val].1.val+1) (by omega)
      (by simp [capColumn,cap,h])
    simp [saddleBand,h,rightBand,collapse,top]
    exact .edge side
  · have cup := (horizontalEdge_mem (rows := rows) row (c := rows[r.val].1.val) (by simp [cap,h])).2
    have step : nextRow (3*rows.length) (3*r.val+1) = 3*r.val+2 := by
      simp [nextRow, show 3*r.val+1 < 3*rows.length by omega, Nat.add_assoc]
    simp [saddleBand,h,downBand,collapse,top,bot,step]
    exact .edge cup

/-- The diagonal corners that represent the incident circles of the
original saddle, indexed by which endpoint of the saddle band is used. -/
def diagonalCorner (rows : Rows n) (r : Fin rows.length) (last : Bool) : Vertex :=
  if last then (r.val+1,rows[r.val].1.val+1) else (r.val,rows[r.val].1.val)

def saddleEnd (rows : Rows n) (r : Fin rows.length) (last : Bool) : Vertex :=
  if last then (saddleBand rows r).2 else (saddleBand rows r).1

private theorem saddleEnd_valid (rows : Rows n) (r : Fin rows.length) (last : Bool) :
    saddleEnd rows r last ∈ darts n (3*rows.length) := by
  obtain ⟨left,right⟩ := (Cylinder.bands_matching n (3*rows.length)).ends _ (saddleBand_mem rows r)
  cases last
  · exact left
  · exact right

private theorem projected_end_connected (rows : Rows n) (r : Fin rows.length) (last : Bool) :
    Connected (closedEdges (routed rows)) (project (saddleEnd rows r last)) (diagonalCorner rows r last) := by
  obtain ⟨left,right⟩ := saddle_projects_diagonal rows r
  cases last
  · change Connected (closedEdges (routed rows)) (project (saddleBand rows r).1) _
    rw [left]
    exact .refl _
  · exact right

theorem saddleEnd_connected_iff (rows : Rows n) (r s : Fin rows.length) (a b : Bool) :
    Connected (smoothingGraph rows) (saddleEnd rows r a) (saddleEnd rows s b) ↔
      Connected (closedEdges (routed rows)) (diagonalCorner rows r a) (diagonalCorner rows s b) := by
  rw [connected_iff (saddleEnd_valid rows r a) (saddleEnd_valid rows s b)]
  have left := projected_end_connected rows r a
  have right := projected_end_connected rows s b
  exact ⟨fun path => left.symm.trans (path.trans right), fun path => left.trans (path.trans right.symm)⟩

/-- A nonempty family parallel in the original smoothing increases the
ribbon boundary count by its size minus two. -/
theorem parallel_saddle_face_count (rows : Rows n) (first : Fin rows.length) (rest : List (Fin rows.length))
    (distinct : (rest ++ [first]).Nodup)
    (different : ¬ Connected (closedEdges (routed rows)) (diagonalCorner rows first false) (diagonalCorner rows first true))
    (parallel : ∀ r ∈ rest,
      (Connected (closedEdges (routed rows)) (diagonalCorner rows r false) (diagonalCorner rows first false) ∧
       Connected (closedEdges (routed rows)) (diagonalCorner rows r true) (diagonalCorner rows first true)) ∨
      (Connected (closedEdges (routed rows)) (diagonalCorner rows r false) (diagonalCorner rows first true) ∧
       Connected (closedEdges (routed rows)) (diagonalCorner rows r true) (diagonalCorner rows first false))) :
    let rot := rotation n (3*rows.length)
    rot.faceCount (rest.map (saddleBand rows) ++ saddleBand rows first :: smoothingBands rows) + 1 =
      rot.faceCount (smoothingBands rows) + rest.length := by
  have certificate := embedded_matching distinct
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] at certificate
  have separate := fun path => different ((saddleEnd_connected_iff rows first first false true).mp path)
  have matched (e : Edge) (he : e ∈ rest.map (saddleBand rows)) :
      (Connected (smoothingGraph rows) e.1 (saddleBand rows first).1 ∧
       Connected (smoothingGraph rows) e.2 (saddleBand rows first).2) ∨
      (Connected (smoothingGraph rows) e.1 (saddleBand rows first).2 ∧
       Connected (smoothingGraph rows) e.2 (saddleBand rows first).1) := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    rcases parallel r hr with ⟨left,right⟩ | ⟨left,right⟩
    · exact .inl ⟨(saddleEnd_connected_iff rows r first false false).mpr left,
        (saddleEnd_connected_iff rows r first true true).mpr right⟩
    · exact .inr ⟨(saddleEnd_connected_iff rows r first false true).mpr left,
        (saddleEnd_connected_iff rows r first true false).mpr right⟩
  have count := (rotation n (3*rows.length)).face_count_add_parallel certificate.1 certificate.2 separate matched
  simpa only [List.length_map] using count

end Jones.RibbonGraph.SmoothingEmbedding
