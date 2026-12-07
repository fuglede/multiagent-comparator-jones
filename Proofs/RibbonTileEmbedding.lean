import Proofs.RibbonSaddleTile

/-! Place the finite boundary calculation at an arbitrary braid row. -/

namespace Jones.RibbonGraph.SaddleTile

open SmoothingEmbedding (Rows capIndex capColumn keepDown keepRight keepBand keep_downBand
  keep_rightBand capIndex_row saddleBand saddleBand_row smoothingBands embedded_matching)
open Cylinder (dart point direction downBand rightBand rotation bandAt)
open ResolutionComponents (closedVertices mem_closedVertices)
open SmoothingOrientation (nextRow)

def augmentedBands (rows : Rows n) (selected : List (Fin rows.length)) : List Edge :=
  selected.map (saddleBand rows) ++ smoothingBands rows

def gridBoundary (rows : Rows n) (selected : List (Fin rows.length)) (a : Vertex) : Vertex :=
  (rotation n (3*rows.length)).boundary (augmentedBands rows selected) a

def gridInterface (a : Vertex) : Bool :=
  ((point a).1%3 == 0) && (direction a == 1 || direction a == 3)

def place (row index : Nat) (a : Dart) : Vertex :=
  dart (3*row+a.level.val, index + if a.right then 1 else 0) a.bearing.val

private theorem augmented_subset (rows : Rows n) (selected : List (Fin rows.length)) :
    augmentedBands rows selected ⊆ Cylinder.bands n (3*rows.length) := by
  intro e mem
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp new
    exact SmoothingEmbedding.saddleBand_mem rows r
  · exact (SmoothingEmbedding.smoothingBands_sublist rows).subset old

private theorem saddleBand_col (rows : Rows n) (r : Fin rows.length) :
    (point (saddleBand rows r).1).2 = rows[r.val].1.val := by
  cases h : rows[r.val].2 <;> simp [saddleBand,h,downBand,rightBand]

private theorem saddleBand_bearing (rows : Rows n) (r : Fin rows.length) :
    direction (saddleBand rows r).1 = if rows[r.val].2 then 1 else 0 := by
  cases h : rows[r.val].2 <;> simp [saddleBand,h,downBand,rightBand]

private theorem added_down_iff {rows : Rows n} {selected : List (Fin rows.length)} (r : Fin rows.length)
    {k c : Nat} (level : k < 3) :
    downBand (3*rows.length) (3*r.val+k,c) ∈ selected.map (saddleBand rows) ↔
      r ∈ selected ∧ rows[r.val].2 = true ∧ k = 1 ∧ c = rows[r.val].1.val := by
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    have row := congrArg (fun e : Edge => e.1.1) eq
    simp only [saddleBand_row, downBand, dart] at row
    have idRow : j = r := Fin.ext (by omega)
    have mid : k = 1 := by have := congrArg Fin.val idRow; omega
    subst j
    have bearing := congrArg (fun e : Edge => direction e.1) eq
    simp only [saddleBand_bearing, downBand, Cylinder.direction_dart _ (by decide : 1 < 4)] at bearing
    have cap : rows[r.val].2 = true := by cases h : rows[r.val].2 <;> simp_all
    have col := congrArg (fun e : Edge => (point e.1).2) eq
    simpa [saddleBand_col, downBand] using
      (show r ∈ selected ∧ rows[r.val].2 = true ∧ k = 1 ∧ c = (point (saddleBand rows r).1).2 from
        ⟨hj,cap,mid,by simpa [downBand] using col.symm⟩)
  · rintro ⟨hr,cap,rfl,rfl⟩
    exact List.mem_map.mpr ⟨r,hr,by simp [saddleBand,cap]⟩

private theorem added_right_iff {rows : Rows n} {selected : List (Fin rows.length)} (r : Fin rows.length)
    {k c : Nat} (level : k < 3) :
    rightBand (3*r.val+k,c) ∈ selected.map (saddleBand rows) ↔
      r ∈ selected ∧ rows[r.val].2 = false ∧ k = 1 ∧ c = rows[r.val].1.val := by
  constructor
  · intro mem
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    have row := congrArg (fun e : Edge => e.1.1) eq
    simp only [saddleBand_row, rightBand, dart] at row
    have idRow : j = r := Fin.ext (by omega)
    have mid : k = 1 := by have := congrArg Fin.val idRow; omega
    subst j
    have bearing := congrArg (fun e : Edge => direction e.1) eq
    simp only [saddleBand_bearing, rightBand, Cylinder.direction_dart _ (by decide : 0 < 4)] at bearing
    have cap : rows[r.val].2 = false := by cases h : rows[r.val].2 <;> simp_all
    have col := congrArg (fun e : Edge => (point e.1).2) eq
    simpa [saddleBand_col, rightBand] using
      (show r ∈ selected ∧ rows[r.val].2 = false ∧ k = 1 ∧ c = (point (saddleBand rows r).1).2 from
        ⟨hj,cap,mid,by simpa [rightBand] using col.symm⟩)
  · rintro ⟨hr,cap,rfl,rfl⟩
    exact List.mem_map.mpr ⟨r,hr,by simp [saddleBand,cap]⟩

private theorem active_down_iff {rows : Rows n} {selected : List (Fin rows.length)} (r : Fin rows.length)
    {k : Nat} (level : k < 3) (right : Bool) :
    downBand (3*rows.length) (3*r.val+k,rows[r.val].1.val + if right then 1 else 0) ∈ augmentedBands rows selected ↔
      hasDown rows[r.val].2 (selected.contains r) k right = true := by
  let i := rows[r.val].1.val
  let c := i + if right then 1 else 0
  have cap := capIndex_row r.isLt
  have max := r.isLt
  have wide := rows[r.val].1.isLt
  have bound : c ≤ n := by cases right <;> simp [c,i] <;> omega
  have raw : downBand (3*rows.length) (3*r.val+k,c) ∈ Cylinder.bands n (3*rows.length) :=
    Cylinder.mem_bands.mpr (.inl
      ⟨(3*r.val+k,c),mem_closedVertices.mpr ⟨by omega,bound⟩,rfl⟩)
  have old : downBand (3*rows.length) (3*r.val+k,c) ∈ smoothingBands rows ↔
      keepDown rows (3*r.val+k,c) = true := by
    simp [smoothingBands,raw,keep_downBand]
  have div : (3*r.val+k)/3 = r.val := by omega
  have mod : (3*r.val+k)%3 = k := by omega
  rw [augmentedBands, List.mem_append, added_down_iff r level, old]
  cases h : rows[r.val].2 <;> cases right <;>
    simp [keepDown,capColumn,cap,h,div,mod,c,i,hasDown] <;> grind

private theorem right_iff {rows : Rows n} {selected : List (Fin rows.length)} (r : Fin rows.length)
    {k c : Nat} (level : k < 3) :
    rightBand (3*r.val+k,c) ∈ augmentedBands rows selected ↔
      c = rows[r.val].1.val ∧ hasAcross rows[r.val].2 (selected.contains r) k = true := by
  let i := rows[r.val].1.val
  have row := r.isLt
  have col := rows[r.val].1.isLt
  have cap := capIndex_row r.isLt
  have div : (3*r.val+k)/3 = r.val := by omega
  have mod : (3*r.val+k)%3 = k := by omega
  have old : rightBand (3*r.val+k,c) ∈ smoothingBands rows ↔
      c = i ∧ k ≠ 0 ∧ rows[r.val].2 = true := by
    constructor
    · intro mem
      have keeps := (List.mem_filter.mp mem).2
      rw [keep_rightBand] at keeps
      cases h : rows[r.val].2
      · simp [keepRight,cap,h,div] at keeps
      · have conditions : k ≠ 0 ∧ i = c := by simpa [keepRight,cap,h,div,mod,i] using keeps
        exact ⟨conditions.2.symm,conditions.1,rfl⟩
    · rintro ⟨rfl,ne,h⟩
      have raw : rightBand (3*r.val+k,i) ∈ Cylinder.bands n (3*rows.length) :=
        Cylinder.mem_bands.mpr (.inr ⟨(3*r.val+k,i),Cylinder.mem_cells.mpr ⟨by omega,col⟩,rfl⟩)
      exact List.mem_filter.mpr ⟨raw,by simp [keep_rightBand,keepRight,cap,h,div,mod,ne,i]⟩
  rw [augmentedBands, List.mem_append, added_right_iff r level, old]
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases casesK with rfl | rfl | rfl <;> cases h : rows[r.val].2 <;>
    simp [hasAcross,i] <;> grind

private theorem right_absent_at_interface {rows : Rows n} {selected : List (Fin rows.length)}
    {r c : Nat} (on : r%3 = 0) : rightBand (r,c) ∉ augmentedBands rows selected := by
  intro mem
  rcases List.mem_append.mp mem with add | old
  · obtain ⟨k, _, eq⟩ := List.mem_map.mp add
    have h := congrArg (fun e : Edge => e.1.1) eq
    simp only [saddleBand_row, rightBand, dart] at h
    omega
  · have h := (List.mem_filter.mp old).2
    simp [keep_rightBand,keepRight,on] at h

private theorem unused_mate {rows : Rows n} {selected : List (Fin rows.length)} {a : Vertex}
    (unused : ∀ e ∈ augmentedBands rows selected, bandAt n (3*rows.length) a ≠ some e) :
    mate (augmentedBands rows selected) a = a := by
  apply mate_of_free
  intro e mem
  have ends := Cylinder.bandAt_spec (augmented_subset rows selected mem)
  constructor <;> intro eq <;> rw [eq] at unused
  · exact unused e mem ends.1
  · exact unused e mem ends.2

private theorem mate_left {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup) {e : Edge}
    (found : bandAt n (3*rows.length) e.1 = some e) :
    mate (augmentedBands rows selected) e.1 = if e ∈ augmentedBands rows selected then e.2 else e.1 := by
  split
  · rename_i mem
    exact ((embedded_matching nd).1.mate_at mem).1
  · rename_i absent
    apply unused_mate
    intro f hf same
    exact absent (Option.some.inj (found.symm.trans same) ▸ hf)

private theorem mate_right {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup) {e : Edge}
    (found : bandAt n (3*rows.length) e.2 = some e) :
    mate (augmentedBands rows selected) e.2 = if e ∈ augmentedBands rows selected then e.1 else e.2 := by
  split
  · rename_i mem
    exact ((embedded_matching nd).1.mate_at mem).2
  · rename_i absent
    apply unused_mate
    intro f hf same
    exact absent (Option.some.inj (found.symm.trans same) ▸ hf)

private theorem mate_east {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup) (r c : Nat) :
    mate (augmentedBands rows selected) (dart (r,c) 0) =
      if rightBand (r,c) ∈ augmentedBands rows selected then dart (r,c+1) 2 else dart (r,c) 0 := by
  by_cases col : c < n
  · apply mate_left nd (e := rightBand (r,c))
    simp [rightBand,bandAt,col]
  · have none : bandAt n (3*rows.length) (dart (r,c) 0) = none := by simp [bandAt,col]
    have absent : rightBand (r,c) ∉ augmentedBands rows selected := by
      intro h
      have found := (Cylinder.bandAt_spec (augmented_subset rows selected h)).1
      rw [show (rightBand (r,c)).1 = dart (r,c) 0 from rfl, none] at found
      cases found
    rw [ite_eq_right absent]
    exact unused_mate (fun _ _ => by simp [none])

private theorem mate_west {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup) (r c : Nat) :
    mate (augmentedBands rows selected) (dart (r,c+1) 2) =
      if rightBand (r,c) ∈ augmentedBands rows selected then dart (r,c) 0 else dart (r,c+1) 2 := by
  apply mate_right nd (e := rightBand (r,c))
  simp [rightBand,bandAt]

private theorem mate_west_zero {rows : Rows n} {selected : List (Fin rows.length)} (r : Nat) :
    mate (augmentedBands rows selected) (dart (r,0) 2) = dart (r,0) 2 :=
  unused_mate (fun _ _ => by simp [bandAt])

private theorem mate_south {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {r : Nat} (row : r < 3*rows.length) (c : Nat) :
    mate (augmentedBands rows selected) (dart (r,c) 1) =
      if downBand (3*rows.length) (r,c) ∈ augmentedBands rows selected then dart (r+1,c) 3 else dart (r,c) 1 := by
  have found : bandAt n (3*rows.length) (downBand (3*rows.length) (r,c)).1 =
      some (downBand (3*rows.length) (r,c)) := by simp [bandAt,downBand]
  have result := mate_left nd found
  simpa only [downBand, Prod.fst, Prod.snd, nextRow, ite_eq_left row] using result

private theorem mate_north {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {r : Nat} (row : r < 3*rows.length) (c : Nat) :
    mate (augmentedBands rows selected) (dart (r+1,c) 3) =
      if downBand (3*rows.length) (r,c) ∈ augmentedBands rows selected then dart (r,c) 1 else dart (r+1,c) 3 := by
  have found : bandAt n (3*rows.length) (downBand (3*rows.length) (r,c)).2 =
      some (downBand (3*rows.length) (r,c)) := by
    simp [bandAt,downBand,nextRow,row,SmoothingOrientation.previousRow]
  have result := mate_right nd found
  simpa only [downBand, Prod.fst, Prod.snd, nextRow, ite_eq_left row] using result

private theorem right_at_level {rows : Rows n} {selected : List (Fin rows.length)} (r : Fin rows.length)
    {k c : Nat} (level : k < 4) :
    rightBand (3*r.val+k,c) ∈ augmentedBands rows selected ↔
      c = rows[r.val].1.val ∧ hasAcross rows[r.val].2 (selected.contains r) k = true := by
  by_cases lt : k < 3
  · exact right_iff r lt
  · have eq : k = 3 := by omega
    subst k
    simp [hasAcross, right_absent_at_interface (by omega : (3*r.val+3)%3 = 0)]

private theorem place_turn (r i : Nat) (a : Dart) :
    Cylinder.turn (place r i a) = place r i (turn a) := by
  exact Cylinder.turn_dart _ a.bearing.isLt

theorem place_test (r i : Nat) (a : Dart) : gridInterface (place r i a) = interface a := by
  have lt := a.level.isLt
  have values : a.level.val = 0 ∨ a.level.val = 1 ∨ a.level.val = 2 ∨ a.level.val = 3 := by omega
  rcases values with v | v | v | v <;> simp [gridInterface,place,a.bearing.isLt,interface,v]

private theorem place_partner {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) (a : Dart)
    (canDown : a.bearing.val = 1 → a.level.val < 3) (canUp : a.bearing.val = 3 → 0 < a.level.val) :
    mate (augmentedBands rows selected) (place r.val rows[r.val].1.val a) =
      place r.val rows[r.val].1.val (partner rows[r.val].2 (selected.contains r) a) := by
  obtain ⟨level,right,bearing⟩ := a
  let i := rows[r.val].1.val
  have hrow := r.isLt
  have levelLt := level.isLt
  have casesHeading : bearing = 0 ∨ bearing = 1 ∨ bearing = 2 ∨ bearing = 3 := by
    have := bearing.isLt
    omega
  rcases casesHeading with rfl | rfl | rfl | rfl
  · cases right
    · change mate _ (dart (3*r.val+level.val,i) 0) = _
      rw [mate_east nd]
      simp only [right_at_level r levelLt]
      simp only [i, true_and]
      cases h : hasAcross rows[r.val].2 (selected.contains r) level.val <;> simp [partner,place,h,-List.contains_eq_mem]
    · change mate _ (dart (3*r.val+level.val,i+1) 0) = _
      rw [mate_east nd]
      simp only [right_at_level r levelLt]
      simp [i,partner,place]
  · have k : level.val < 3 := canDown rfl
    have row : 3*r.val+level.val < 3*rows.length := by omega
    change mate _ (dart (3*r.val+level.val,i+if right then 1 else 0) 1) = _
    rw [mate_south nd row]
    have used : downBand (3*rows.length) (3*r.val+level.val,i+if right then 1 else 0) ∈ augmentedBands rows selected ↔
        hasDown rows[r.val].2 (selected.contains r) level.val right = true := active_down_iff r k right
    simp only [used]
    cases h : hasDown rows[r.val].2 (selected.contains r) level.val right <;>
      simp [partner,place,i,k,h,Nat.add_assoc,-List.contains_eq_mem] <;> rfl
  · cases right
    · cases hi : i with
      | zero =>
        change mate _ (dart (3*r.val+level.val,i) 2) = _
        rw [hi, mate_west_zero]
        have col : rows[r.val].1.val = 0 := hi
        simp [partner,place,col]
      | succ c =>
        change mate _ (dart (3*r.val+level.val,i) 2) = _
        rw [hi, mate_west nd]
        have col : rows[r.val].1.val = c+1 := hi
        simp [right_at_level r levelLt,partner,place,col]
    · change mate _ (dart (3*r.val+level.val,i+1) 2) = _
      rw [mate_west nd]
      simp only [right_at_level r levelLt]
      simp only [i, true_and]
      cases h : hasAcross rows[r.val].2 (selected.contains r) level.val <;> simp [partner,place,h,-List.contains_eq_mem]
  · have k : 0 < level.val := canUp rfl
    have lt : level.val-1 < 3 := by omega
    have row : 3*r.val+(level.val-1) < 3*rows.length := by omega
    have step : 3*r.val+(level.val-1)+1 = 3*r.val+level.val := by omega
    have mateStep := mate_north (rows := rows) nd row (i+if right then 1 else 0)
    rw [step] at mateStep
    have used : downBand (3*rows.length) (3*r.val+(level.val-1),i+if right then 1 else 0) ∈
        augmentedBands rows selected ↔ hasDown rows[r.val].2 (selected.contains r) (level.val-1) right = true :=
      active_down_iff r lt right
    simp only [used] at mateStep
    change mate _ (dart (3*r.val+level.val,i+if right then 1 else 0) 3) = _
    rw [mateStep]
    cases h : hasDown rows[r.val].2 (selected.contains r) (level.val-1) right <;> simp [partner,place,i,k,h,-List.contains_eq_mem] <;> rfl

/-- Every tile step through a band internal to the tile agrees with the
actual boundary permutation on the cylindrical subdivision. -/
theorem place_boundary {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) (a : Dart)
    (canDown : a.bearing.val = 1 → a.level.val < 3) (canUp : a.bearing.val = 3 → 0 < a.level.val) :
    gridBoundary rows selected (place r.val rows[r.val].1.val a) =
      place r.val rows[r.val].1.val (boundary rows[r.val].2 (selected.contains r) a) := by
  change Cylinder.turn (mate _ _) = _
  rw [place_partner nd r a canDown canUp, place_turn]
  rfl

private theorem notInterface_down {a : Dart} (h : interface a = false) (direction : a.bearing.val = 1) :
    a.level.val < 3 := by
  have bound := a.level.isLt
  by_cases lt : a.level.val < 3
  · exact lt
  · have eq : a.level.val = 3 := by omega
    simp [interface,direction,eq] at h

private theorem notInterface_up {a : Dart} (h : interface a = false) (direction : a.bearing.val = 3) :
    0 < a.level.val := by
  by_cases pos : 0 < a.level.val
  · exact pos
  · have eq : a.level.val = 0 := by omega
    simp [interface,direction,eq] at h

private theorem tile_visit_map {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) (fuel : Nat) (a : Dart) :
    let embed := place r.val rows[r.val].1.val
    firstVisit (gridBoundary rows selected) gridInterface fuel (embed a) =
      (firstVisit (boundary rows[r.val].2 (selected.contains r)) interface fuel a).map embed := by
  exact firstVisit_map _ _ _ _ _ (place_test _ _) (fun x stop =>
    place_boundary nd r x (notInterface_down stop) (notInterface_up stop)) fuel a

/-- The first return of an entering dart in the active columns of a
concrete braid tile is the entry in the checked local table. -/
theorem grid_firstReturn_active {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) (bottom right : Bool) :
    let embed := place r.val rows[r.val].1.val
    firstVisit (gridBoundary rows selected) gridInterface 16 (gridBoundary rows selected (embed (inward bottom right))) =
      some (embed (routeOut (effectiveCap rows[r.val].2 (selected.contains r) bottom right) bottom right)) := by
  dsimp only
  rw [place_boundary nd r _ (by cases bottom <;> cases right <;> decide) (by cases bottom <;> cases right <;> decide), tile_visit_map nd]
  change (firstReturn rows[r.val].2 (selected.contains r) (inward bottom right)).map _ = _
  rw [firstReturn_eq]
  rfl

/-- No orbit is confined to the active columns inside a concrete tile. -/
theorem grid_firstVisit_active {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) (a : Dart) :
    (firstVisit (gridBoundary rows selected) gridInterface 16 (place r.val rows[r.val].1.val a)).isSome = true := by
  rw [tile_visit_map nd]
  simpa only [Option.isSome_map] using
    firstVisit_some rows[r.val].2 (selected.contains r) a.level a.right a.bearing

private theorem down_present_away {rows : Rows n} {selected : List (Fin rows.length)}
    (r : Fin rows.length) {k c : Nat} (level : k < 3) (col : c ≤ n)
    (left : c ≠ rows[r.val].1.val) (right : c ≠ rows[r.val].1.val+1) :
    downBand (3*rows.length) (3*r.val+k,c) ∈ augmentedBands rows selected := by
  have hr := r.isLt
  have ri : (3*r.val+k)/3 = r.val := by omega
  have raw : downBand (3*rows.length) (3*r.val+k,c) ∈ Cylinder.bands n (3*rows.length) :=
    Cylinder.mem_bands.mpr (.inl ⟨_,mem_closedVertices.mpr ⟨by omega,col⟩,rfl⟩)
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨raw,?_⟩
  cases h : rows[r.val].2 <;> simp [keep_downBand,keepDown,capColumn,ri,capIndex_row hr,h,left,right]

def placeColumn (row col : Nat) (a : Dart) : Vertex :=
  Cylinder.dart (3*row+a.level.val,col) a.bearing.val

private theorem fixed_column_boundary {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) {c : Nat} (col : c ≤ n) (left : c ≠ rows[r.val].1.val)
    (right : c ≠ rows[r.val].1.val+1) (a : Dart)
    (canDown : a.bearing.val = 1 → a.level.val < 3) (canUp : a.bearing.val = 3 → 0 < a.level.val) :
    gridBoundary rows selected (placeColumn r.val c a) =
      placeColumn r.val c (boundary false false a) := by
  obtain ⟨level,side,bearing⟩ := a
  have lev := level.isLt
  have hr := r.isLt
  have b : bearing = 0 ∨ bearing = 1 ∨ bearing = 2 ∨ bearing = 3 := by
    have := bearing.isLt
    omega
  have rflTurn (a : Dart) : Cylinder.turn (placeColumn r.val c a) = placeColumn r.val c (turn a) :=
    Cylinder.turn_dart _ a.bearing.isLt
  change Cylinder.turn (mate _ _) = placeColumn r.val c (turn (partner false false ⟨level,side,bearing⟩))
  rw [← rflTurn]
  apply congrArg Cylinder.turn
  rcases b with rfl | rfl | rfl | rfl
  · change mate _ (dart (3*r.val+level.val,c) 0) = _
    rw [mate_east nd]
    simp [right_at_level r lev,left,partner,placeColumn,hasAcross]
  · have k : level.val < 3 := canDown rfl
    have h := down_present_away (selected := selected) r k col left right
    change mate _ (dart (3*r.val+level.val,c) 1) = _
    rw [mate_south nd (by omega)]
    simp [h,partner,placeColumn,k,hasDown,Nat.add_assoc]
    rfl
  · cases c with
    | zero =>
      change mate _ (dart (3*r.val+level.val,0) 2) = _
      rw [mate_west_zero]
      simp [partner,placeColumn,hasAcross]
    | succ c =>
      change mate _ (dart (3*r.val+level.val,c+1) 2) = _
      rw [mate_west nd]
      have ne : c ≠ rows[r.val].1.val := by omega
      simp [right_at_level r lev,ne,partner,placeColumn,hasAcross]
  · have k : 0 < level.val := canUp rfl
    have lt : level.val-1 < 3 := by omega
    have row : 3*r.val+(level.val-1) < 3*rows.length := by omega
    have step : 3*r.val+(level.val-1)+1 = 3*r.val+level.val := by omega
    have h := down_present_away (selected := selected) r lt col left right
    have north := mate_north nd row c
    rw [step, ite_eq_left h] at north
    change mate _ (dart (3*r.val+level.val,c) 3) = _
    rw [north]
    simp [partner,placeColumn,k,hasDown]

private theorem column_test (r c : Nat) (a : Dart) : gridInterface (placeColumn r c a) = interface a := by
  have lt := a.level.isLt
  have values : a.level.val = 0 ∨ a.level.val = 1 ∨ a.level.val = 2 ∨ a.level.val = 3 := by omega
  rcases values with v | v | v | v <;> simp [gridInterface,placeColumn,a.bearing.isLt,interface,v]

private theorem column_visit_map {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) {c : Nat} (col : c ≤ n) (left : c ≠ rows[r.val].1.val)
    (right : c ≠ rows[r.val].1.val+1) (fuel : Nat) (a : Dart) :
    firstVisit (gridBoundary rows selected) gridInterface fuel (placeColumn r.val c a) =
      (firstVisit (boundary false false) interface fuel a).map (placeColumn r.val c) :=
  firstVisit_map _ _ _ _ _ (column_test _ _) (fun x stop =>
    fixed_column_boundary nd r col left right x (notInterface_down stop) (notInterface_up stop)) fuel a

theorem grid_firstReturn_away {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) {c : Nat} (col : c ≤ n) (left : c ≠ rows[r.val].1.val)
    (right : c ≠ rows[r.val].1.val+1) (bottom : Bool) :
    let embed := placeColumn r.val c
    firstVisit (gridBoundary rows selected) gridInterface 16 (gridBoundary rows selected (embed (inward bottom false))) =
      some (embed (outward (!bottom) false)) := by
  dsimp only
  rw [fixed_column_boundary nd r col left right _ (by cases bottom <;> decide) (by cases bottom <;> decide),
    column_visit_map nd r col left right]
  change (firstReturn false false (inward bottom false)).map _ = _
  rw [firstReturn_eq]
  rfl

theorem grid_firstVisit_away {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) {c : Nat} (col : c ≤ n) (left : c ≠ rows[r.val].1.val)
    (right : c ≠ rows[r.val].1.val+1) (a : Dart) :
    (firstVisit (gridBoundary rows selected) gridInterface 16 (placeColumn r.val c a)).isSome = true := by
  rw [column_visit_map nd r col left right]
  simpa only [Option.isSome_map] using firstVisit_some false false a.level a.right a.bearing

private theorem interface_east {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {r : Nat} (on : r%3 = 0) (c : Nat) :
    gridBoundary rows selected (dart (r,c) 0) = dart (r,c) 1 := by
  change Cylinder.turn (mate _ _) = _
  rw [mate_east nd, ite_eq_right (right_absent_at_interface on)]
  exact Cylinder.turn_dart _ (by decide)

private theorem interface_west {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {r : Nat} (on : r%3 = 0) (c : Nat) :
    gridBoundary rows selected (dart (r,c) 2) = dart (r,c) 3 := by
  change Cylinder.turn (mate _ _) = _
  cases c with
  | zero =>
    rw [mate_west_zero]
    exact Cylinder.turn_dart _ (by decide)
  | succ c =>
    rw [mate_west nd, ite_eq_right (right_absent_at_interface on)]
    exact Cylinder.turn_dart _ (by decide)

private theorem wrap_used {rows : Rows n} {selected : List (Fin rows.length)} {c : Nat} (col : c ≤ n) :
    downBand (3*rows.length) (3*rows.length,c) ∈ augmentedBands rows selected := by
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨Cylinder.mem_bands.mpr (.inl
    ⟨(3*rows.length,c),mem_closedVertices.mpr ⟨Nat.le_refl _,col⟩,rfl⟩), ?_⟩
  have rem : (3*rows.length)%3 = 0 := by omega
  simp [keep_downBand, keepDown, rem]

/-- At the closure seam both directions continue without a turnback. -/
theorem grid_firstReturn_seam {rows : Rows n} {selected : List (Fin rows.length)}
    (nd : selected.Nodup) {c : Nat} (col : c ≤ n) :
    firstVisit (gridBoundary rows selected) gridInterface 16
        (gridBoundary rows selected (dart (3*rows.length,c) 1)) = some (dart (0,c) 1) ∧
    firstVisit (gridBoundary rows selected) gridInterface 16
        (gridBoundary rows selected (dart (0,c) 3)) = some (dart (3*rows.length,c) 3) := by
  let e := downBand (3*rows.length) (3*rows.length,c)
  have last : e.2 = dart (0,c) 3 := by simp [e,downBand,nextRow]
  have ambient := Cylinder.bandAt_spec (augmented_subset rows selected (wrap_used col))
  have travelDown := mate_left nd ambient.1
  have travelUp := mate_right nd ambient.2
  rw [ite_eq_left (wrap_used col), last] at travelDown
  rw [ite_eq_left (wrap_used col), last] at travelUp
  have down : gridBoundary rows selected (dart (3*rows.length,c) 1) = dart (0,c) 0 := by
    change Cylinder.turn (mate _ e.1) = _
    rw [travelDown]
    exact Cylinder.turn_dart _ (by decide)
  have up : gridBoundary rows selected (dart (0,c) 3) = dart (3*rows.length,c) 2 := by
    change Cylinder.turn (mate _ _) = _
    rw [travelUp]
    exact Cylinder.turn_dart _ (by decide)
  have mod : (3*rows.length)%3 = 0 := by omega
  constructor
  · rw [down]
    simp [firstVisit,gridInterface,interface_east nd (by decide : 0%3 = 0)]
  · rw [up]
    simp [firstVisit,gridInterface,interface_west nd mod,mod]

/-- Every dart of the concrete smoothing reaches the row interfaces. -/
theorem grid_firstVisit_some {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {a : Vertex} (mem : a ∈ Cylinder.darts n (3*rows.length)) :
    (firstVisit (gridBoundary rows selected) gridInterface 16 a).isSome = true := by
  obtain ⟨row,col⟩ := Cylinder.mem_darts.mp mem
  let j := (point a).1
  let c := (point a).2
  let bearing := direction a
  have lt := Cylinder.direction_lt a
  change j ≤ 3*rows.length at row
  change c ≤ n at col
  change bearing < 4 at lt
  have repr : dart (j,c) bearing = a := Cylinder.dart_point a
  by_cases on : j%3 = 0
  · have casesH : bearing = 0 ∨ bearing = 1 ∨ bearing = 2 ∨ bearing = 3 := by omega
    rw [← repr]
    rcases casesH with h | h | h | h
    · simp [firstVisit,gridInterface,h,on,interface_east nd on]
    · simp [firstVisit,gridInterface,h,on]
    · simp [firstVisit,gridInterface,h,on,interface_west nd on]
    · simp [firstVisit,gridInterface,h,on]
  · have inside : j/3 < rows.length := by omega
    let r : Fin rows.length := ⟨j/3,inside⟩
    let level : Fin 4 := ⟨j%3,by omega⟩
    let h : Fin 4 := ⟨bearing,lt⟩
    have rowRep : 3*r.val+level.val = j := by dsimp [r,level]; omega
    by_cases left : c = rows[r.val].1.val
    · have eq : place r.val rows[r.val].1.val ⟨level,false,h⟩ = a := by
        simpa [place,rowRep,← left,h] using repr
      rw [← eq]
      exact grid_firstVisit_active nd r _
    by_cases right : c = rows[r.val].1.val+1
    · have eq : place r.val rows[r.val].1.val ⟨level,true,h⟩ = a := by
        simpa [place,rowRep,← right,h] using repr
      rw [← eq]
      exact grid_firstVisit_active nd r _
    · have eq : placeColumn r.val c ⟨level,false,h⟩ = a := by
        simpa [placeColumn,rowRep,h] using repr
      rw [← eq]
      exact grid_firstVisit_away nd r col left right _

end Jones.RibbonGraph.SaddleTile
