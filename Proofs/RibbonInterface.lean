import Proofs.RibbonTileEmbedding

/-! The ribbon boundary count can be computed on its first-return map. -/

namespace Jones.RibbonGraph.SaddleTile

open ComponentGraph DirectedCutComponents
open SmoothingEmbedding (Rows embedded_matching)
open Cylinder (darts rotation)

theorem FirstArrival.unique {α : Type} {step : α → α} {stop : α → Bool} {a b c : α}
    (left : FirstArrival step stop a b) (right : FirstArrival step stop a c) : b = c := by
  induction left generalizing c with
  | here yes =>
    cases right with
    | here _ => rfl
    | advance no _ => rw [yes] at no; cases no
  | advance no rest ih =>
    cases right with
    | here yes => rw [no] at yes; cases yes
    | advance _ other => exact ih other

private theorem FirstArrival.path {step : Vertex → Vertex} {stop : Vertex → Bool} {a b : Vertex}
    (h : FirstArrival step stop a b) (vs : List Vertex) (closed : ∀ x ∈ vs, step x ∈ vs) (ha : a ∈ vs) :
    b ∈ vs ∧ stop b = true ∧ Connected (vs.map fun x => (x,step x)) a b := by
  induction h with
  | here yes => exact ⟨ha,yes,.refl _⟩
  | @advance x y _ _ ih =>
    obtain ⟨endpoint,yes,path⟩ := ih (closed _ ha)
    have edge : Connected (vs.map fun t => (t,step t)) x (step x) :=
      .edge (List.mem_map.mpr ⟨x,ha,rfl⟩)
    exact ⟨endpoint,yes,edge.trans path⟩

def interfaceDarts (n m : Nat) : List Vertex := (darts n (3*m)).filter gridInterface

/-- Compress a boundary path to its first marked dart. -/
def firstInterface (rows : Rows n) (selected : List (Fin rows.length)) (a : Vertex) : Vertex :=
  (firstVisit (gridBoundary rows selected) gridInterface 16 a).getD a

def returned (rows : Rows n) (selected : List (Fin rows.length)) (a : Vertex) : Vertex :=
  firstInterface rows selected (gridBoundary rows selected a)

theorem returned_of_visit {rows : Rows n} {selected : List (Fin rows.length)} {a b : Vertex}
    (visit : firstVisit (gridBoundary rows selected) gridInterface 16 (gridBoundary rows selected a) = some b) :
    returned rows selected a = b := by
  simp [returned,firstInterface,visit]

def returnEdges (rows : Rows n) (selected : List (Fin rows.length)) : List Edge :=
  (interfaceDarts n rows.length).map fun a => (a,returned rows selected a)

private theorem arrives {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {a : Vertex} (mem : a ∈ darts n (3*rows.length)) :
    FirstArrival (gridBoundary rows selected) gridInterface a (firstInterface rows selected a) := by
  have success := grid_firstVisit_some nd mem
  cases h : firstVisit (gridBoundary rows selected) gridInterface 16 a with
  | none => simp [h] at success
  | some b =>
    simpa [firstInterface,h] using firstVisit_arrival h

private theorem boundary_valid {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {a : Vertex} (mem : a ∈ darts n (3*rows.length)) :
    gridBoundary rows selected a ∈ darts n (3*rows.length) :=
  ((rotation n (3*rows.length)).boundary_permutes (embedded_matching nd).1).mem_iff.mp
    (List.mem_map_of_mem mem)

private theorem projects {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {a : Vertex} (mem : a ∈ darts n (3*rows.length)) :
    firstInterface rows selected a ∈ interfaceDarts n rows.length ∧
      Connected ((rotation n (3*rows.length)).faceEdges (augmentedBands rows selected))
        a (firstInterface rows selected a) := by
  obtain ⟨valid,mark,path⟩ :=
    (arrives nd mem).path _ (fun _ => boundary_valid nd) mem
  exact ⟨List.mem_filter.mpr ⟨valid,mark⟩,path⟩

theorem firstInterface_marked {rows : Rows n} {selected : List (Fin rows.length)} {a : Vertex}
    (mark : gridInterface a = true) : firstInterface rows selected a = a := by
  simp [firstInterface,firstVisit,mark]

private theorem firstInterface_unmarked {rows : Rows n} {selected : List (Fin rows.length)}
    (nd : selected.Nodup) {a : Vertex} (mem : a ∈ darts n (3*rows.length)) (mark : gridInterface a = false) :
    firstInterface rows selected a = returned rows selected a :=
  FirstArrival.unique (arrives nd mem) (.advance mark (arrives nd (boundary_valid nd mem)))

/-- Since every boundary circuit meets a row interface, compression to
first returns preserves the number of ribbon boundary circuits. -/
theorem face_count_eq_return_count (rows : Rows n) {selected : List (Fin rows.length)} (nd : selected.Nodup) :
    (rotation n (3*rows.length)).faceCount (augmentedBands rows selected) =
      graphComponentCount (interfaceDarts n rows.length) (returnEdges rows selected) := by
  let rot := rotation n (3*rows.length)
  change graphComponentCount rot.darts (rot.faceEdges (augmentedBands rows selected)) = _
  apply graphComponentCount_eq_of_projection rot.darts (interfaceDarts n rows.length)
    (rot.faceEdges (augmentedBands rows selected)) (returnEdges rows selected) rot.nodup
    (rot.nodup.filter _)
    (fun e he => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact ⟨ha,boundary_valid nd ha⟩)
    (fun e he => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      exact ⟨ha,(projects nd (boundary_valid nd (List.mem_filter.mp ha).1)).1⟩)
    (firstInterface rows selected)
  · exact fun _ ha => (projects nd ha).1
  · intro y hy
    obtain ⟨valid,mark⟩ := List.mem_filter.mp hy
    exact ⟨y,valid,firstInterface_marked mark⟩
  · intro a ha b hb eq
    exact (projects nd ha).2.trans (by rw [eq]; exact (projects nd hb).2.symm)
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    change Connected _ (firstInterface rows selected a) (returned rows selected a)
    cases h : gridInterface a
    · rw [firstInterface_unmarked nd ha h]
      exact .refl _
    · rw [firstInterface_marked h]
      exact .edge (List.mem_map_of_mem (List.mem_filter.mpr ⟨ha,h⟩))
  · intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨valid,mark⟩ := List.mem_filter.mp ha
    have hits := projects nd (boundary_valid nd valid)
    obtain ⟨endValid,endMark⟩ := List.mem_filter.mp hits.1
    refine ⟨a,valid,returned rows selected a,endValid,firstInterface_marked mark,
      firstInterface_marked endMark,?_⟩
    have edge : Connected (rot.faceEdges (augmentedBands rows selected)) a (gridBoundary rows selected a) :=
      .edge (List.mem_map.mpr ⟨a,valid,rfl⟩)
    exact edge.trans hits.2

end Jones.RibbonGraph.SaddleTile
