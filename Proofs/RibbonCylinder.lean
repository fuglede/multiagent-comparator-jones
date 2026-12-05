import Proofs.RibbonEulerDeficit
import Proofs.SmoothingOrientation

/-!
# A cylindrical grid with Euler equality

Rows are cyclic and columns have two boundary rims. Each grid point has
four darts in east, south, west, north order. Horizontal darts pointing
out of a rim stay free.
-/

namespace Jones.RibbonGraph.Cylinder

open ComponentGraph DirectedCutComponents ResolutionComponents
open SmoothingOrientation (nextRow previousRow)

def dart (p : Vertex) (dir : Nat) : Vertex := (p.1, 4 * p.2 + dir)

def point (a : Vertex) : Vertex := (a.1, a.2 / 4)

def direction (a : Vertex) : Nat := a.2 % 4

@[simp] theorem point_dart (p : Vertex) {dir : Nat} (h : dir < 4) : point (dart p dir) = p := by
  apply Prod.ext
  · rfl
  · simp only [point, dart]
    omega

@[simp] theorem direction_dart (p : Vertex) {dir : Nat} (h : dir < 4) : direction (dart p dir) = dir := by
  simp only [direction, dart]
  omega

@[simp] theorem dart_point (a : Vertex) : dart (point a) (direction a) = a := by
  apply Prod.ext
  · rfl
  · simp only [point, dart, direction]
    omega

theorem direction_lt (a : Vertex) : direction a < 4 := Nat.mod_lt _ (by decide)

private theorem next_bound (m r : Nat) : nextRow m r ≤ m := by
  unfold nextRow
  split <;> omega

private theorem previous_bound {m r : Nat} (h : r ≤ m) : previousRow m r ≤ m := by
  unfold previousRow
  split <;> omega

private theorem next_previous {m r : Nat} (h : r ≤ m) : nextRow m (previousRow m r) = r := by
  unfold previousRow
  split
  · next eq => simp [nextRow, eq]
  · unfold nextRow
    split <;> omega

private theorem previous_next {m r : Nat} (h : r ≤ m) : previousRow m (nextRow m r) = r := by
  unfold nextRow
  split
  · simp [previousRow]
  · simp [previousRow]
    omega

def darts (n m : Nat) : List Vertex := closedVertices (4*n+3) m

theorem mem_darts {n m : Nat} {a : Vertex} : a ∈ darts n m ↔ (point a).1 ≤ m ∧ (point a).2 ≤ n := by
  rw [darts, mem_closedVertices]
  simp only [point]
  omega

theorem dart_mem {n m : Nat} {p : Vertex} {dir : Nat} (row : p.1 ≤ m) (col : p.2 ≤ n) (h : dir < 4) :
    dart p dir ∈ darts n m := mem_darts.mpr (by simpa only [point_dart p h] using And.intro row col)

def turn (a : Vertex) : Vertex := dart (point a) ((direction a + 1) % 4)

theorem turn_dart (p : Vertex) {dir : Nat} (h : dir < 4) : turn (dart p dir) = dart p ((dir+1)%4) := by
  simp only [turn, point_dart p h, direction_dart p h]

private theorem turn_mem {n m : Nat} {a : Vertex} (h : a ∈ darts n m) : turn a ∈ darts n m :=
  dart_mem (mem_darts.mp h).1 (mem_darts.mp h).2 (Nat.mod_lt _ (by decide))

private theorem turn_perm (n m : Nat) : ((darts n m).map turn).Perm (darts n m) := by
  have nd : (darts n m).Nodup := closedVertices_nodup _ _
  have mapped : ((darts n m).map turn).Nodup := by
    refine List.pairwise_map.mpr (nd.imp ?_)
    intro x y ne eq
    apply ne
    have same := congrArg point eq
    have dirs := congrArg direction eq
    simp only [turn, point_dart _ (Nat.mod_lt _ (by decide : 0 < 4))] at same
    simp only [turn, direction_dart _ (Nat.mod_lt _ (by decide : 0 < 4))] at dirs
    have dx := direction_lt x
    have dy := direction_lt y
    have eqDir : direction x = direction y := by omega
    rw [← dart_point x, ← dart_point y, same, eqDir]
  apply (List.perm_ext_iff_of_nodup mapped nd).mpr
  intro a
  constructor
  · rintro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact turn_mem hx
  · intro h
    obtain ⟨row,col⟩ := mem_darts.mp h
    let pred := (direction a+3)%4
    have lt : pred < 4 := Nat.mod_lt _ (by decide)
    apply List.mem_map.mpr
    refine ⟨dart (point a) pred, dart_mem row col lt, ?_⟩
    rw [turn_dart _ lt, show (pred+1)%4 = direction a by
      have := direction_lt a
      dsimp [pred]
      omega, dart_point]

/-- The clockwise rotation of the four darts at each point. -/
def rotation (n m : Nat) : Rotation where
  darts := darts n m
  rotate := turn
  nodup := closedVertices_nodup _ _
  permutes := turn_perm n m

/-- Starting points of the horizontal bands, one per column gap. -/
def cells (n m : Nat) : List Vertex :=
  (List.range (m+1)).flatMap fun r => (List.range n).map fun c => (r,c)

theorem mem_cells {n m : Nat} {p : Vertex} : p ∈ cells n m ↔ p.1 ≤ m ∧ p.2 < n := by
  cases n with
  | zero => simp [cells]
  | succ n => exact mem_closedVertices.trans (by simp [Nat.lt_succ_iff])

theorem cells_nodup (n m : Nat) : (cells n m).Nodup := by
  cases n with
  | zero =>
    unfold cells
    have empty (rs : List Nat) : (rs.flatMap fun r => (List.range 0).map fun c => (r,c)) = [] := by
      induction rs <;> simp_all
    rw [empty]
    simp
  | succ n => exact closedVertices_nodup _ _

private theorem cells_length (n m : Nat) : (cells n m).length = (m+1)*n := by
  unfold cells
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  change ((List.range (m+1)).map (Function.const Nat n)).sum = _
  rw [List.map_const, List.length_range, List.sum_replicate_nat]

def downBand (m : Nat) (p : Vertex) : Edge :=
  (dart p 1, dart (nextRow m p.1, p.2) 3)

def rightBand (p : Vertex) : Edge :=
  (dart p 0, dart (p.1, p.2+1) 2)

def bands (n m : Nat) : List Edge :=
  (closedVertices n m).map (downBand m) ++ (cells n m).map rightBand

theorem mem_bands {n m : Nat} {e : Edge} : e ∈ bands n m ↔
    (∃ p ∈ closedVertices n m, downBand m p = e) ∨ (∃ p ∈ cells n m, rightBand p = e) := by
  simp only [bands, List.mem_append, List.mem_map]

private theorem bands_nodup (n m : Nat) : (bands n m).Nodup := by
  unfold bands
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr ((closedVertices_nodup _ _).imp ?_)
    intro p q ne eq
    exact ne (by simpa [downBand] using congrArg (point ∘ Prod.fst) eq)
  · refine List.pairwise_map.mpr ((cells_nodup _ _).imp ?_)
    intro p q ne eq
    exact ne (by simpa [rightBand] using congrArg (point ∘ Prod.fst) eq)
  · rintro e he f hf eq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hf
    have impossible := congrArg (direction ∘ Prod.fst) eq
    simp [downBand, rightBand] at impossible

/-- Recover the ambient band incident to a dart, if present. -/
def bandAt (n m : Nat) (a : Vertex) : Option Edge :=
  let p := point a
  match direction a with
  | 0 => if p.2 < n then some (rightBand p) else none
  | 1 => some (downBand m p)
  | 2 => if 0 < p.2 then some (rightBand (p.1,p.2-1)) else none
  | _ => some (downBand m (previousRow m p.1, p.2))

private theorem bandAt_spec {n m : Nat} {e : Edge} (he : e ∈ bands n m) :
    bandAt n m e.1 = some e ∧ bandAt n m e.2 = some e := by
  rcases mem_bands.mp he with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · have row := (mem_closedVertices.mp hp).1
    constructor
    · simp [bandAt, downBand]
    · simp [bandAt, downBand, previous_next row]
  · have col := (mem_cells.mp hp).2
    constructor
    · simp [bandAt, rightBand, col]
    · simp [bandAt, rightBand]

private theorem bands_ends {n m : Nat} {e : Edge} (he : e ∈ bands n m) :
    e.1 ∈ darts n m ∧ e.2 ∈ darts n m ∧ e.1 ≠ e.2 := by
  rcases mem_bands.mp he with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · obtain ⟨row,col⟩ := mem_closedVertices.mp hp
    refine ⟨dart_mem row col (by decide), dart_mem (next_bound _ _) col (by decide), ?_⟩
    intro eq
    have dirs := congrArg direction eq
    simp [downBand] at dirs
  · obtain ⟨row,col⟩ := mem_cells.mp hp
    refine ⟨dart_mem row (Nat.le_of_lt col) (by decide), dart_mem row (by omega) (by decide), ?_⟩
    intro eq
    have dirs := congrArg direction eq
    simp [rightBand] at dirs

theorem bands_matching (n m : Nat) : Matching (rotation n m) (bands n m) := by
  suffices general : ∀ (es : List Edge), es.Nodup → es ⊆ bands n m → Matching (rotation n m) es by
    exact general _ (bands_nodup _ _) (fun _ h => h)
  intro es nd sub
  induction es with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have old : e ∈ bands n m := sub List.mem_cons_self
    obtain ⟨left,right,ne⟩ := bands_ends old
    refine ⟨left,right,ne,?_,?_,ih nd (fun _ h => sub (List.mem_cons_of_mem _ h))⟩
    · intro f hf
      obtain ⟨l,r⟩ := bandAt_spec (sub (List.mem_cons_of_mem _ hf))
      have oldL := (bandAt_spec old).1
      constructor <;> intro eq <;> rw [eq] at oldL
      · exact fresh ((Option.some.inj (oldL.symm.trans l)).symm ▸ hf)
      · exact fresh ((Option.some.inj (oldL.symm.trans r)).symm ▸ hf)
    · intro f hf
      obtain ⟨l,r⟩ := bandAt_spec (sub (List.mem_cons_of_mem _ hf))
      have oldR := (bandAt_spec old).2
      constructor <;> intro eq <;> rw [eq] at oldR
      · exact fresh ((Option.some.inj (oldR.symm.trans l)).symm ▸ hf)
      · exact fresh ((Option.some.inj (oldR.symm.trans r)).symm ▸ hf)

private theorem bandAt_free {n m : Nat} {a : Vertex} (none : bandAt n m a = none) : Free (bands n m) a := by
  intro e he
  obtain ⟨left,right⟩ := bandAt_spec he
  constructor <;> intro eq <;> rw [eq] at none
  · rw [left] at none
    cases none
  · rw [right] at none
    cases none

def boundary (n m : Nat) (a : Vertex) : Vertex := (rotation n m).boundary (bands n m) a

theorem boundary_east {n m r c : Nat} (row : r ≤ m) (col : c < n) :
    boundary n m (dart (r,c) 0) = dart (r,c+1) 3 := by
  have he : rightBand (r,c) ∈ bands n m := mem_bands.mpr
    (.inr ⟨(r,c),mem_cells.mpr ⟨row,col⟩,rfl⟩)
  have pair := ((bands_matching n m).mate_at he).1
  change turn (mate (bands n m) (dart (r,c) 0)) = _
  rw [show mate (bands n m) (dart (r,c) 0) = dart (r,c+1) 2 from pair]
  exact turn_dart _ (by decide)

theorem boundary_rim_east (n m r : Nat) :
    boundary n m (dart (r,n) 0) = dart (r,n) 1 := by
  have free : Free (bands n m) (dart (r,n) 0) := bandAt_free (by simp [bandAt])
  change turn (mate (bands n m) (dart (r,n) 0)) = _
  rw [mate_of_free free]
  exact turn_dart _ (by decide)

theorem boundary_south {n m r c : Nat} (row : r ≤ m) (col : c ≤ n) :
    boundary n m (dart (r,c) 1) = dart (nextRow m r,c) 0 := by
  have he : downBand m (r,c) ∈ bands n m := mem_bands.mpr
    (.inl ⟨(r,c),mem_closedVertices.mpr ⟨row,col⟩,rfl⟩)
  have pair := ((bands_matching n m).mate_at he).1
  change turn (mate (bands n m) (dart (r,c) 1)) = _
  rw [show mate (bands n m) (dart (r,c) 1) = dart (nextRow m r,c) 3 from pair]
  exact turn_dart _ (by decide)

theorem boundary_west {n m r c : Nat} (row : r ≤ m) (col : c < n) :
    boundary n m (dart (r,c+1) 2) = dart (r,c) 1 := by
  have he : rightBand (r,c) ∈ bands n m := mem_bands.mpr
    (.inr ⟨(r,c),mem_cells.mpr ⟨row,col⟩,rfl⟩)
  have pair := ((bands_matching n m).mate_at he).2
  change turn (mate (bands n m) (dart (r,c+1) 2)) = _
  rw [show mate (bands n m) (dart (r,c+1) 2) = dart (r,c) 0 from pair]
  exact turn_dart _ (by decide)

theorem boundary_rim_west (n m r : Nat) :
    boundary n m (dart (r,0) 2) = dart (r,0) 3 := by
  have free : Free (bands n m) (dart (r,0) 2) := bandAt_free (by simp [bandAt])
  change turn (mate (bands n m) (dart (r,0) 2)) = _
  rw [mate_of_free free]
  exact turn_dart _ (by decide)

theorem boundary_north {n m r c : Nat} (row : r ≤ m) (col : c ≤ n) :
    boundary n m (dart (r,c) 3) = dart (previousRow m r,c) 2 := by
  have he : downBand m (previousRow m r,c) ∈ bands n m := mem_bands.mpr
    (.inl ⟨(previousRow m r,c),mem_closedVertices.mpr ⟨previous_bound row,col⟩,rfl⟩)
  have pair := ((bands_matching n m).mate_at he).2
  change turn (mate (bands n m) (dart (r,c) 3)) = _
  have head : (downBand m (previousRow m r,c)).2 = dart (r,c) 3 := by
    simp [downBand, next_previous row]
  rw [head] at pair
  rw [pair]
  exact turn_dart _ (by decide)

private theorem faces_step {n m : Nat} {a b : Vertex} (ha : a ∈ darts n m)
    (step : boundary n m a = b) : Connected ((rotation n m).faceEdges (bands n m)) a b :=
  .edge (List.mem_map.mpr ⟨a,ha,by rw [← step]; rfl⟩)

private theorem rotate_step {n m : Nat} {p : Vertex} (row : p.1 ≤ m) (col : p.2 ≤ n) {k : Nat}
    (lt : k < 4) :
    Connected (rotation n m).rotationEdges (dart p k) (dart p ((k+1)%4)) :=
  .edge (List.mem_map.mpr ⟨dart p k,dart_mem row col lt,Prod.ext rfl (turn_dart p lt)⟩)

private theorem rotate_path {n m : Nat} {p : Vertex} (row : p.1 ≤ m) (col : p.2 ≤ n) {k : Nat}
    (lt : k < 4) : Connected (rotation n m).rotationEdges (dart p 0) (dart p k) := by
  induction k with
  | zero => exact .refl _
  | succ j ih =>
    have step := rotate_step row col (k := j) (by omega)
    rw [Nat.mod_eq_of_lt lt] at step
    exact (ih (by omega)).trans step

private theorem rotation_valid {n m : Nat} {e : Edge} (he : e ∈ (rotation n m).rotationEdges) :
    e.1 ∈ darts n m ∧ e.2 ∈ darts n m := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact ⟨ha,turn_mem ha⟩

private theorem graph_valid {n m : Nat} {e : Edge} (he : e ∈ (rotation n m).graphEdges (bands n m)) :
    e.1 ∈ darts n m ∧ e.2 ∈ darts n m := by
  rcases List.mem_append.mp he with he | he
  · exact rotation_valid he
  · exact ((bands_matching n m).ends e he)

private theorem faces_valid {n m : Nat} {e : Edge} (he : e ∈ (rotation n m).faceEdges (bands n m)) :
    e.1 ∈ darts n m ∧ e.2 ∈ darts n m := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  exact ⟨ha,((rotation n m).boundary_permutes (bands_matching n m)).mem_iff.mp
    (List.mem_map_of_mem ha)⟩

private theorem count_by_fibers (vs keys : List Vertex) (edges : List Edge)
    (nd : vs.Nodup) (kn : keys.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs)
    (key : Vertex → Vertex) (maps : ∀ a ∈ vs, key a ∈ keys) (onto : ∀ p ∈ keys, ∃ a ∈ vs, key a = p)
    (fiber : ∀ a ∈ vs, ∀ b ∈ vs, key a = key b → Connected edges a b)
    (constant : ∀ e ∈ edges, key e.1 = key e.2) : graphComponentCount vs edges = keys.length := by
  have count := graphComponentCount_eq_of_projection vs keys edges [] nd kn valid
    (fun _ h => (List.not_mem_nil h).elim) key maps onto fiber
    (fun e he => constant e he ▸ .refl _) (fun _ h => (List.not_mem_nil h).elim)
  simpa [graphComponentCount, singletons] using count

theorem vertex_count (n m : Nat) : (rotation n m).vertexCount = (m+1)*(n+1) := by
  change graphComponentCount (darts n m) (rotation n m).rotationEdges = _
  have length : (closedVertices n m).length = (m+1)*(n+1) := cells_length _ _
  rw [← length]
  apply count_by_fibers (darts n m) (closedVertices n m) (rotation n m).rotationEdges
    (rotation n m).nodup (closedVertices_nodup _ _) (fun _ => rotation_valid) point
  · intro a ha
    exact mem_closedVertices.mpr (mem_darts.mp ha)
  · intro p hp
    obtain ⟨row,col⟩ := mem_closedVertices.mp hp
    exact ⟨dart p 0,dart_mem row col (by decide),point_dart p (by decide)⟩
  · intro a ha b hb eq
    obtain ⟨ar, ac⟩ := mem_darts.mp ha
    obtain ⟨br, bc⟩ := mem_darts.mp hb
    have left := rotate_path ar ac (direction_lt a)
    have right := rotate_path br bc (direction_lt b)
    rw [dart_point] at left right
    rw [eq] at left
    exact left.symm.trans right
  · intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact (point_dart _ (Nat.mod_lt _ (by decide))).symm

theorem bands_length (n m : Nat) : (bands n m).length = (m+1)*(n+1) + (m+1)*n := by
  simp only [bands, List.length_append, List.length_map]
  change (cells (n+1) m).length + (cells n m).length = _
  rw [cells_length, cells_length]

private theorem all_dart_cases {n m : Nat} {a : Vertex} (ha : a ∈ darts n m) :
    ∃ r ≤ m, ∃ c ≤ n, ∃ k < 4, a = dart (r,c) k :=
  ⟨(point a).1,(mem_darts.mp ha).1,(point a).2,(mem_darts.mp ha).2,direction a,direction_lt a,(dart_point a).symm⟩

private theorem to_graph {n m : Nat} {a b : Vertex} (path : Connected (rotation n m).rotationEdges a b) :
    Connected ((rotation n m).graphEdges (bands n m)) a b :=
  path.map id _ _ (fun _ h => .edge (List.mem_append_left _ h))

private theorem down_path {n m r c : Nat} (row : r < m) (col : c ≤ n) :
    Connected ((rotation n m).graphEdges (bands n m)) (dart (r,c) 0) (dart (r+1,c) 0) := by
  have he : downBand m (r,c) ∈ bands n m := mem_bands.mpr
    (.inl ⟨(r,c),mem_closedVertices.mpr ⟨Nat.le_of_lt row,col⟩,rfl⟩)
  have link : Connected ((rotation n m).graphEdges (bands n m)) (dart (r,c) 1) (dart (r+1,c) 3) := by
    have mem := List.mem_append_right (rotation n m).rotationEdges he
    simpa [downBand, nextRow, row] using (Connected.edge mem :
      Connected ((rotation n m).graphEdges (bands n m)) (downBand m (r,c)).1 (downBand m (r,c)).2)
  exact (to_graph (rotate_path (Nat.le_of_lt row) col (k := 1) (by decide))).trans
    (link.trans (to_graph (rotate_path (by omega) col (k := 3) (by decide))).symm)

private theorem right_path {n m r c : Nat} (row : r ≤ m) (col : c < n) :
    Connected ((rotation n m).graphEdges (bands n m)) (dart (r,c) 0) (dart (r,c+1) 0) := by
  have he : rightBand (r,c) ∈ bands n m := mem_bands.mpr
    (.inr ⟨(r,c),mem_cells.mpr ⟨row,col⟩,rfl⟩)
  have link : Connected ((rotation n m).graphEdges (bands n m)) (dart (r,c) 0) (dart (r,c+1) 2) :=
    .edge (List.mem_append_right _ he)
  exact link.trans (to_graph (rotate_path row (by omega) (k := 2) (by decide))).symm

private theorem graph_from_origin {n m : Nat} {a : Vertex} (ha : a ∈ darts n m) :
    Connected ((rotation n m).graphEdges (bands n m)) (dart (0,0) 0) a := by
  obtain ⟨r,row,c,col,k,lt,rfl⟩ := all_dart_cases ha
  have across (j : Nat) (hj : j ≤ n) :
      Connected ((rotation n m).graphEdges (bands n m)) (dart (0,0) 0) (dart (0,j) 0) := by
    induction j with
    | zero => exact .refl _
    | succ i ih => exact (ih (by omega)).trans (right_path (by omega) (by omega))
  have down (i : Nat) (hi : i ≤ m) :
      Connected ((rotation n m).graphEdges (bands n m)) (dart (0,c) 0) (dart (i,c) 0) := by
    induction i with
    | zero => exact .refl _
    | succ j ih => exact (ih (by omega)).trans (down_path (by omega) col)
  exact (across c col).trans ((down r row).trans (to_graph (rotate_path row col lt)))

theorem component_count (n m : Nat) : (rotation n m).componentCount (bands n m) = 1 := by
  change graphComponentCount (darts n m) ((rotation n m).graphEdges (bands n m)) = ([(0,0)] : List Vertex).length
  apply count_by_fibers (darts n m) [(0,0)] _ (rotation n m).nodup (by simp)
    (fun _ => graph_valid) (fun _ => (0,0))
  · simp
  · intro p hp
    have eq := List.mem_singleton.mp hp
    exact ⟨dart (0,0) 0,dart_mem (by simp) (by simp) (by decide),eq.symm⟩
  · intro a ha b hb _
    exact (graph_from_origin ha).symm.trans (graph_from_origin hb)
  · intros
    rfl

/-- Each face label is a cell or one of the two rims. -/
def faceKeys (n m : Nat) : List Vertex := cells n m ++ [(m+1,0),(m+1,1)]

def faceKey (n m : Nat) (a : Vertex) : Vertex :=
  let p := point a
  match direction a with
  | 0 => if p.2 < n then p else (m+1,0)
  | 1 => if p.2 < n then (nextRow m p.1,p.2) else (m+1,0)
  | 2 => if p.2 = 0 then (m+1,1) else (nextRow m p.1,p.2-1)
  | _ => if p.2 = 0 then (m+1,1) else (p.1,p.2-1)

private theorem faceKeys_nodup (n m : Nat) : (faceKeys n m).Nodup := by
  refine List.nodup_append.mpr ⟨cells_nodup _ _, by simp, ?_⟩
  intro p hp q hq eq
  have row := (mem_cells.mp hp).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> have eqRow := congrArg Prod.fst eq <;> simp at eqRow <;> omega

private theorem faceKey_mem {n m : Nat} {a : Vertex} (ha : a ∈ darts n m) : faceKey n m a ∈ faceKeys n m := by
  obtain ⟨r,row,c,col,k,dir,rfl⟩ := all_dart_cases ha
  have eastRim : (m+1,0) ∈ faceKeys n m := List.mem_append_right _ (by simp)
  have westRim : (m+1,1) ∈ faceKeys n m := List.mem_append_right _ (by simp)
  have inner (r c : Nat) (hr : r ≤ m) (hc : c < n) : (r,c) ∈ faceKeys n m :=
    List.mem_append_left _ (mem_cells.mpr ⟨hr,hc⟩)
  have dk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases dk with rfl | rfl | rfl | rfl
  · by_cases hi : c < n
    · simpa [faceKey, hi] using inner r c row hi
    · simpa [faceKey, hi] using eastRim
  · by_cases hi : c < n
    · simpa [faceKey, hi] using inner (nextRow m r) c (next_bound _ _) hi
    · simpa [faceKey, hi] using eastRim
  · by_cases eq : c = 0
    · simpa [faceKey, eq] using westRim
    · simpa [faceKey, eq] using inner (nextRow m r) (c-1) (next_bound _ _) (by omega)
  · by_cases eq : c = 0
    · simpa [faceKey, eq] using westRim
    · simpa [faceKey, eq] using inner r (c-1) row (by omega)

private theorem faceKey_step {n m : Nat} {a : Vertex} (ha : a ∈ darts n m) :
    faceKey n m (boundary n m a) = faceKey n m a := by
  obtain ⟨r,row,c,col,k,dir,rfl⟩ := all_dart_cases ha
  have dk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases dk with rfl | rfl | rfl | rfl
  · by_cases hi : c < n
    · rw [boundary_east row hi]
      simp [faceKey, hi]
    · have eq : c = n := by omega
      subst c
      rw [boundary_rim_east]
      simp [faceKey]
  · rw [boundary_south row col]
    simp [faceKey]
  · cases c with
    | zero =>
      rw [boundary_rim_west]
      simp [faceKey]
    | succ c =>
      have hi : c < n := by omega
      rw [boundary_west row hi]
      simp [faceKey, hi]
  · rw [boundary_north row col]
    simp [faceKey, next_previous row]

/-- A dart on each face, at the east edge of a cell or at row zero on a rim. -/
def faceRepresentative (n m : Nat) (p : Vertex) : Vertex :=
  if p.1 ≤ m then dart p 0 else
    if p.2 = 0 then dart (0,n) 0 else dart (0,0) 2

private theorem faceKey_onto {n m : Nat} {p : Vertex} (hp : p ∈ faceKeys n m) :
    faceRepresentative n m p ∈ darts n m ∧ faceKey n m (faceRepresentative n m p) = p := by
  have rimRow : ¬ m+1 ≤ m := by omega
  rcases List.mem_append.mp hp with hi | hr
  · obtain ⟨row,col⟩ := mem_cells.mp hi
    refine ⟨?_, ?_⟩
    · simpa [faceRepresentative, row] using (dart_mem row (Nat.le_of_lt col) (dir := 0) (by decide))
    · simp [faceRepresentative, row, faceKey, col]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have mem : dart (0,n) 0 ∈ darts n m := dart_mem (by simp) (by simp) (by decide)
      exact ⟨by simpa [faceRepresentative, rimRow] using mem, by simp [faceRepresentative, rimRow, faceKey]⟩
    · have mem : dart (0,0) 2 ∈ darts n m := dart_mem (by simp) (by simp) (by decide)
      exact ⟨by simpa [faceRepresentative, rimRow] using mem, by simp [faceRepresentative, rimRow, faceKey]⟩

private theorem east_rim_path {n m r : Nat} (row : r ≤ m) :
    Connected ((rotation n m).faceEdges (bands n m)) (dart (0,n) 0) (dart (r,n) 0) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    have row' : r ≤ m := by omega
    have start := faces_step (dart_mem row' (Nat.le_refl n) (by decide)) (boundary_rim_east n m r)
    have step := faces_step (dart_mem row' (Nat.le_refl n) (by decide)) (boundary_south row' (Nat.le_refl n))
    have noWrap : nextRow m r = r+1 := by simp [nextRow, show r < m by omega]
    rw [noWrap] at step
    exact (ih row').trans (start.trans step)

private theorem west_rim_path {n m r : Nat} (row : r ≤ m) :
    Connected ((rotation n m).faceEdges (bands n m)) (dart (0,0) 2) (dart (r,0) 2) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    have col : 0 ≤ n := Nat.zero_le _
    have start := faces_step (dart_mem row col (by decide)) (boundary_rim_west n m (r+1))
    have step := faces_step (dart_mem row col (by decide)) (boundary_north row col)
    have noWrap : previousRow m (r+1) = r := by simp [previousRow]
    rw [noWrap] at step
    exact (ih (by omega)).trans (start.trans step).symm

private theorem west_cell_path {n m r c : Nat} (row : r ≤ m) (col : c < n) :
    Connected ((rotation n m).faceEdges (bands n m)) (dart (r,c+1) 2) (dart (nextRow m r,c) 0) := by
  have start := faces_step (dart_mem row (by omega : c+1 ≤ n) (by decide)) (boundary_west row col)
  have step := faces_step (dart_mem row (Nat.le_of_lt col) (by decide)) (boundary_south row (Nat.le_of_lt col))
  exact start.trans step

private theorem face_to_representative {n m : Nat} {a : Vertex} (ha : a ∈ darts n m) :
    Connected ((rotation n m).faceEdges (bands n m)) a (faceRepresentative n m (faceKey n m a)) := by
  obtain ⟨r,row,c,col,k,dir,rfl⟩ := all_dart_cases ha
  have rimRow : ¬ m+1 ≤ m := by omega
  have dk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases dk with rfl | rfl | rfl | rfl
  · by_cases hi : c < n
    · simpa [faceKey, faceRepresentative, row, hi] using
        (Connected.refl (edges := (rotation n m).faceEdges (bands n m)) (dart (r,c) 0))
    · have eq : c = n := by omega
      subst c
      simpa [faceKey, faceRepresentative, rimRow] using (east_rim_path (n := n) row).symm
  · by_cases hi : c < n
    · have step := faces_step (dart_mem row col (by decide)) (boundary_south row col)
      simpa [faceKey, faceRepresentative, hi, next_bound] using step
    · have eq : c = n := by omega
      subst c
      have step := faces_step (dart_mem row (Nat.le_refl n) (by decide)) (boundary_rim_east n m r)
      simpa [faceKey, faceRepresentative, rimRow] using (step.symm.trans (east_rim_path row).symm)
  · cases c with
    | zero =>
      simpa [faceKey, faceRepresentative, rimRow] using (west_rim_path (n := n) row).symm
    | succ c =>
      have path := west_cell_path row (by omega : c < n)
      simpa [faceKey, faceRepresentative, next_bound] using path
  · cases c with
    | zero =>
      have step := faces_step (dart_mem row col (by decide)) (boundary_rim_west n m r)
      simpa [faceKey, faceRepresentative, rimRow] using (step.symm.trans (west_rim_path row).symm)
    | succ c =>
      have step := faces_step (dart_mem row col (by decide)) (boundary_north row col)
      have path := step.trans (west_cell_path (previous_bound row) (by omega : c < n))
      simpa [faceKey, faceRepresentative, row, next_previous row] using path

/-- Each column gap has one quadrilateral face per row, and each rim
contributes one more boundary circuit. -/
theorem face_count (n m : Nat) : (rotation n m).faceCount (bands n m) = (m+1)*n + 2 := by
  change graphComponentCount (darts n m) ((rotation n m).faceEdges (bands n m)) = _
  have length : (faceKeys n m).length = (m+1)*n+2 := by
    simp [faceKeys, cells_length]
  rw [← length]
  apply count_by_fibers (darts n m) (faceKeys n m) _ (rotation n m).nodup
    (faceKeys_nodup _ _) (fun _ => faces_valid) (faceKey n m)
  · intro a ha
    exact faceKey_mem ha
  · intro p hp
    exact ⟨faceRepresentative n m p,(faceKey_onto hp).1,(faceKey_onto hp).2⟩
  · intro a ha b hb same
    have left := face_to_representative ha
    rw [same] at left
    exact left.trans (face_to_representative hb).symm
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact (faceKey_step ha).symm

/-- The full cylindrical grid has Euler equality, including zero gaps
or a single cyclic row. -/
theorem deficit_zero (n m : Nat) : (rotation n m).deficit (bands n m) = 0 := by
  unfold Rotation.deficit
  rw [component_count, bands_length, vertex_count, face_count]
  omega

/-- Any band subgraph of this grid inherits Euler equality. -/
theorem subgraph_deficit_zero {n m : Nat} {selected : List Edge} (sub : selected.Sublist (bands n m)) :
    (rotation n m).deficit selected = 0 :=
  (rotation n m).deficit_eq_zero_of_sublist (bands_matching _ _) sub (deficit_zero _ _)

/-- A list of distinct ambient bands can be supplied in any order. -/
theorem subgraph_of_subset {n m : Nat} {selected : List Edge} (nd : selected.Nodup)
    (sub : selected ⊆ bands n m) :
    Matching (rotation n m) selected ∧ (rotation n m).deficit selected = 0 := by
  let used := (bands n m).filter (fun e => selected.contains e)
  have filterSub : used.Sublist (bands n m) := List.filter_sublist
  have perm : used.Perm selected := by
    refine (List.perm_ext_iff_of_nodup ((bands_nodup _ _).filter _) nd).mpr ?_
    intro e
    simp only [List.mem_filter, List.contains_iff_mem]
    exact ⟨And.right, fun mem => ⟨sub mem,mem⟩⟩
  have matched := (bands_matching n m).sublist filterSub
  refine ⟨matched.perm perm, ?_⟩
  rw [← (rotation n m).deficit_perm matched perm]
  exact subgraph_deficit_zero filterSub

end Jones.RibbonGraph.Cylinder
