import Proofs.ComponentLayout

/-!
# Relabeling frontier vertices

The fold uses equality of vertices only. A window of a few rows can use
fixed labels and be transported by an injection to its actual heights.
-/

namespace Jones.ComponentFrontier

def relabel (f : Vertex → Vertex) (cs : Components) : Components := cs.map (List.map f)
def relabelEdge (f : Vertex → Vertex) (e : Edge) : Edge := (f e.1, f e.2)

private theorem contains_relabel (f : Vertex → Vertex) (hf : Function.Injective f)
    (v : Vertex) (c : List Vertex) : (c.map f).contains (f v) = c.contains v := by
  have h : f v ∈ c.map f ↔ v ∈ c := by
    constructor
    · intro hv
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hv
      simpa only [hf he] using hx
    · exact fun hv => List.mem_map.mpr ⟨v, hv, rfl⟩
  simp only [List.contains_eq_mem, h]

private def incident (e : Edge) (c : List Vertex) : Bool :=
  c.contains e.1 || c.contains e.2

private theorem incident_relabel (f : Vertex → Vertex) (hf : Function.Injective f)
    (e : Edge) (c : List Vertex) :
    incident (relabelEdge f e) (c.map f) = incident e c := by
  simp only [incident, relabelEdge, contains_relabel f hf]

private theorem join_eq (cs : Components) (e : Edge) :
    joinComponents cs e =
      (cs.filter (incident e)).flatten :: cs.filter (not ∘ incident e) := by
  rw [joinComponents, List.partition_eq_filter_filter]
  rfl

theorem relabel_join (f : Vertex → Vertex) (hf : Function.Injective f) (cs : Components) (e : Edge) :
    relabel f (joinComponents cs e) = joinComponents (relabel f cs) (relabelEdge f e) := by
  simp only [relabel, join_eq, List.map_cons, List.filter_map, Function.comp_def,
    incident_relabel f hf, List.map_flatten]

theorem relabel_fold (f : Vertex → Vertex) (hf : Function.Injective f)
    (cs : Components) (es : List Edge) :
    relabel f (es.foldl joinComponents cs) =
      (es.map (relabelEdge f)).foldl joinComponents (relabel f cs) := by
  induction es generalizing cs with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, relabel_join f hf]

theorem relabel_project (f : Vertex → Vertex) (keep keep' : Vertex → Bool)
    (agree : ∀ v, keep' (f v) = keep v) (cs : Components) :
    relabel f (project keep cs) = project keep' (relabel f cs) := by
  simp [relabel, project, List.map_map, List.filter_map, Function.comp_def, agree]

theorem relabel_length (f : Vertex → Vertex) (cs : Components) : (relabel f cs).length = cs.length :=
  List.length_map _

end Jones.ComponentFrontier
