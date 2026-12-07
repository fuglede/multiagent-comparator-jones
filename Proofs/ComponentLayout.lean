import Proofs.ComponentFrontier
import Init.Data.List.Perm

/-!
# Permuting component layouts

The component fold ignores the order of its blocks and the order of
vertices in each block. This lets a reduced frontier be represented by
the same lists in a fixed order after each row.
-/

namespace Jones.ComponentFrontier

private def bagSetoid : Setoid (List Vertex) :=
  ⟨List.Perm, ⟨.refl, .symm, .trans⟩⟩

private abbrev Bag := Quotient bagSetoid
private def bag (c : List Vertex) : Bag := Quotient.mk _ c

private theorem bag_eq {x y : List Vertex} (h : x.Perm y) : bag x = bag y :=
  Quotient.sound (s := bagSetoid) h

private def bagAppend (x y : Bag) : Bag :=
  Quotient.liftOn₂ x y (fun a b => bag (a ++ b)) fun _ _ _ _ m n =>
    bag_eq (List.Perm.append m n)

private theorem bagAppend_assoc (x y z : Bag) :
    bagAppend (bagAppend x y) z = bagAppend x (bagAppend y z) := by
  induction x, y, z using Quotient.inductionOn₃ with
  | h a b c => exact congrArg bag (List.append_assoc a b c)

private theorem bagAppend_comm (x y : Bag) : bagAppend x y = bagAppend y x := by
  induction x, y using Quotient.inductionOn₂ with
  | h a b => exact bag_eq List.perm_append_comm

private def bagSum (cs : List Bag) : Bag := cs.foldr bagAppend (bag [])

private theorem bagSum_perm {x y : List Bag} (h : x.Perm y) : bagSum x = bagSum y := by
  apply List.Perm.foldr_eq' h
  intro a _ b _ c
  rw [← bagAppend_assoc, bagAppend_comm b a, bagAppend_assoc]

private theorem bag_flatten (cs : Components) :
    bag cs.flatten = bagSum (cs.map bag) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change bagAppend (bag c) (bag cs.flatten) = bagAppend (bag c) (bagSum (cs.map bag))
    rw [ih]

private def incident (e : Edge) (c : List Vertex) : Bool :=
  c.contains e.1 || c.contains e.2

private theorem incident_perm (e : Edge) {c d : List Vertex} (h : c.Perm d) :
    incident e c = incident e d := by
  simp only [incident, List.contains_eq_mem, h.mem_iff]

private def bagIncident (e : Edge) (c : Bag) : Bool :=
  Quotient.liftOn c (incident e) (fun _ _ h => incident_perm e h)

private def bagFilter (keep : Vertex → Bool) (c : Bag) : Bag :=
  Quotient.liftOn c (fun vs => bag (vs.filter keep)) (fun _ _ h => bag_eq (List.Perm.filter keep h))

private def layout (cs : Components) : List Bag := cs.map bag

/-- Two layouts differ by reordering blocks and permuting vertices within
blocks. The number of empty blocks is retained. -/
def LayoutEq (cs ds : Components) : Prop := (layout cs).Perm (layout ds)

theorem LayoutEq.refl (cs : Components) : LayoutEq cs cs := List.Perm.refl _
theorem LayoutEq.symm {cs ds : Components} (h : LayoutEq cs ds) : LayoutEq ds cs :=
  List.Perm.symm h
theorem LayoutEq.trans {cs ds es : Components} (h : LayoutEq cs ds) (k : LayoutEq ds es) :
    LayoutEq cs es := List.Perm.trans h k

theorem LayoutEq.length_eq {cs ds : Components} (h : LayoutEq cs ds) : cs.length = ds.length := by
  simpa only [layout, List.length_map] using List.Perm.length_eq h

theorem LayoutEq.of_perm {cs ds : Components} (h : cs.Perm ds) : LayoutEq cs ds :=
  h.map bag

theorem LayoutEq.cons {a b : List Vertex} {cs ds : Components}
    (head : a.Perm b) (tail : LayoutEq cs ds) : LayoutEq (a :: cs) (b :: ds) := by
  change (bag a :: layout cs).Perm (bag b :: layout ds)
  rw [bag_eq head]
  exact List.Perm.cons _ tail

/-- Permutations within corresponding components preserve the layout. -/
theorem LayoutEq.of_componentMap {cs : Components} {f g : List Vertex → List Vertex}
    (h : ∀ c ∈ cs, (f c).Perm (g c)) : LayoutEq (cs.map f) (cs.map g) := by
  apply List.Perm.of_eq
  simp only [layout,List.map_map,Function.comp_def]
  exact List.map_inj_left.mpr (fun c hc => bag_eq (h c hc))

/-- Equivalent layouts have the same vertices, with multiplicity. -/
theorem LayoutEq.flatten_perm {cs ds : Components} (h : LayoutEq cs ds) :
    cs.flatten.Perm ds.flatten := by
  apply Quotient.exact (s := bagSetoid)
  change bag cs.flatten = bag ds.flatten
  rw [bag_flatten,bag_flatten]
  exact bagSum_perm h

theorem LayoutEq.append {a b c d : Components} (h : LayoutEq a b) (k : LayoutEq c d) :
    LayoutEq (a ++ c) (b ++ d) := by
  simpa only [LayoutEq, layout, List.map_append] using List.Perm.append h k

private theorem bags_filter_eq (e : Edge) (cs : Components) :
    layout (cs.filter (incident e)) = (layout cs).filter (bagIncident e) := by
  simp only [layout, List.filter_map]
  rfl

private theorem bags_filter_not_eq (e : Edge) (cs : Components) :
    layout (cs.filter (not ∘ incident e)) = (layout cs).filter (not ∘ bagIncident e) := by
  simp only [layout, List.filter_map]
  rfl

private theorem layout_join (e : Edge) (cs : Components) :
    layout (joinComponents cs e) =
      bagSum ((layout cs).filter (bagIncident e)) :: (layout cs).filter (not ∘ bagIncident e) := by
  rw [joinComponents, List.partition_eq_filter_filter]
  change bag ((cs.filter (incident e)).flatten) :: layout (cs.filter (not ∘ incident e)) = _
  rw [bag_flatten]
  change bagSum (layout (cs.filter (incident e))) :: _ = _
  rw [bags_filter_eq, bags_filter_not_eq]

theorem LayoutEq.join (e : Edge) {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (joinComponents cs e) (joinComponents ds e) := by
  unfold LayoutEq
  rw [layout_join, layout_join, bagSum_perm (List.Perm.filter _ h)]
  exact .cons _ (List.Perm.filter _ h)

theorem LayoutEq.fold (es : List Edge) {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (es.foldl joinComponents cs) (es.foldl joinComponents ds) := by
  induction es generalizing cs ds with
  | nil => exact h
  | cons e es ih => exact ih (h.join e)

theorem LayoutEq.project (keep : Vertex → Bool) {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (project keep cs) (project keep ds) := by
  have project_layout (a : Components) :
      layout (ComponentFrontier.project keep a) = (layout a).map (bagFilter keep) := by
    simp only [layout, ComponentFrontier.project, List.map_map]
    rfl
  change (layout (ComponentFrontier.project keep cs)).Perm (layout (ComponentFrontier.project keep ds))
  rw [project_layout, project_layout]
  exact List.Perm.map (bagFilter keep) h

theorem LayoutEq.advance (n r : Nat) (i : Fin n) (route : Routing)
    {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (advance n r i route cs) (advance n r i route ds) :=
  ((h.append (.refl _)).fold _).project _

private theorem LayoutEq.map_components (f : List Vertex → List Vertex)
    (preserves : ∀ {a b}, a.Perm b → (f a).Perm (f b)) {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (cs.map f) (ds.map f) := by
  let bagMap (b : Bag) : Bag := Quotient.liftOn b (fun c => bag (f c)) (fun _ _ hp => bag_eq (preserves hp))
  have map_layout (a : Components) : layout (a.map f) = (layout a).map bagMap := by
    simp only [layout,List.map_map]
    rfl
  change (layout (cs.map f)).Perm (layout (ds.map f))
  rw [map_layout,map_layout]
  exact List.Perm.map bagMap h

theorem LayoutEq.map_vertices (f : Vertex → Vertex) {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (cs.map (List.map f)) (ds.map (List.map f)) :=
  h.map_components _ (List.Perm.map f)

theorem LayoutEq.flatMap_vertices (f : Vertex → List Vertex) {cs ds : Components} (h : LayoutEq cs ds) :
    LayoutEq (cs.map (List.flatMap f)) (ds.map (List.flatMap f)) :=
  h.map_components _ (List.Perm.flatMap_right f)

/-- Adding already completed components has no effect on a row transition. -/
theorem advance_append_empty (n r : Nat) (i : Fin n) (route : Routing)
    (cs : Components) (k : Nat) :
    LayoutEq (advance n r i route (cs ++ List.replicate k []))
      (advance n r i route cs ++ List.replicate k []) := by
  let completed : Components := List.replicate k []
  let current := frontier n (r + 1)
  have rearrange : (cs ++ completed ++ current).Perm (cs ++ current ++ completed) := by
    simpa only [List.append_assoc] using
      List.Perm.append_left cs (List.perm_append_comm : (completed ++ current).Perm (current ++ completed))
  have move := ((LayoutEq.of_perm rearrange).fold (rowEdges r i route)).project (keepAfter r)
  rw [fold_append_empty] at move
  simpa only [advance, completed, current, project, List.map_append, List.map_replicate,
    List.filter_nil] using move

private def insertVertex (v : Vertex) : List Vertex → List Vertex
  | [] => [v]
  | x :: xs =>
    if v.1 < x.1 || (v.1 == x.1 && v.2 ≤ x.2)
    then v :: x :: xs
    else x :: insertVertex v xs

private theorem insertVertex_perm (v : Vertex) (xs : List Vertex) :
    (insertVertex v xs).Perm (v :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [insertVertex]
    split
    · exact .refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap v x xs)

private def sortVertices : List Vertex → List Vertex
  | [] => []
  | v :: vs => insertVertex v (sortVertices vs)

private theorem sortVertices_perm (vs : List Vertex) : (sortVertices vs).Perm vs := by
  induction vs with
  | nil => exact .refl _
  | cons v vs ih => exact (insertVertex_perm _ _).trans (.cons _ ih)

/-- Sort vertices lexicographically inside each component. Finite layout
comparisons can use ordinary decidable list permutations after this sort. -/
def sortComponents (cs : Components) : Components := cs.map sortVertices

private theorem layout_sortComponents (cs : Components) : layout (sortComponents cs) = layout cs := by
  unfold sortComponents layout
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro c _
  exact bag_eq (sortVertices_perm c)

theorem LayoutEq.of_sorted_perm {cs ds : Components}
    (h : (sortComponents cs).Perm (sortComponents ds)) : LayoutEq cs ds := by
  have move := h.map bag
  change (layout (sortComponents cs)).Perm (layout (sortComponents ds)) at move
  rwa [layout_sortComponents, layout_sortComponents] at move

end Jones.ComponentFrontier
