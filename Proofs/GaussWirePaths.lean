import Proofs.GaussPortBracket

/-! Read the Gauss wiring as oriented paths, with the cyclic closing wire
explicit. The bracket is independent of where the cyclic code is cut. -/

namespace Jones.GaussReidemeister

open PortBracket

def visitWire (a b : Event) : Edge := (a.leave,b.enter)

def visitPath (a : Event) : Code → List Edge
  | [] => []
  | b :: rest => visitWire a b :: visitPath b rest

theorem visitPath_append (a : Event) (u v : Code) :
    visitPath a (u ++ v) = visitPath a u ++ visitPath (u.getLastD a) v := by
  induction u generalizing a with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append, visitPath, ih, List.getLastD_cons]

private theorem zip_wires (a : Event) (u : Code) (last : Event) :
    (((a::u).zip (u++[last])).map (fun (e,f) => visitWire e f)) = visitPath a (u++[last]) := by
  induction u generalizing a with
  | nil => rfl
  | cons h t ih => simp [visitPath,ih]

theorem portDiagram_wires_cons (a : Event) (u : Code) :
    (portDiagram (a :: u)).wires = visitPath a (u ++ [a]) := zip_wires a u a

theorem portDiagram_wires_two (a b : Event) (u v : Code) :
    (portDiagram ((a::u) ++ (b::v))).wires =
      (visitPath a u ++ [visitWire (u.getLastD a) b]) ++
      (visitPath b v ++ [visitWire (v.getLastD b) a]) := by
  simp only [List.cons_append, portDiagram_wires_cons]
  rw [List.append_assoc, visitPath_append]
  simp only [List.cons_append, visitPath]
  rw [visitPath_append]
  simp only [visitPath, List.append_assoc, List.cons_append, List.nil_append]

private theorem perm_undirected {a b : List Edge} (p : a.Perm b) (e : Edge) :
    undirected a e ↔ undirected b e := by
  unfold undirected
  exact or_congr p.mem_iff p.mem_iff

theorem portDiagram_cycle (u v : Code) (h : (portDiagram (u ++ v)).vertices.Nodup) :
    (portDiagram (u ++ v)).bracket = (portDiagram (v ++ u)).bracket := by
  cases u with
  | nil => simp
  | cons a u =>
    cases v with
    | nil => simp
    | cons b v =>
      apply Diagram.bracket_congr h
      · simp only [portDiagram, List.flatMap_append]
        exact List.perm_append_comm
      · intro e
        rw [portDiagram_wires_two, portDiagram_wires_two]
        exact perm_undirected List.perm_append_comm e
      · simp only [portDiagram, List.filter_append, List.map_append]
        exact List.perm_append_comm

end Jones.GaussReidemeister
