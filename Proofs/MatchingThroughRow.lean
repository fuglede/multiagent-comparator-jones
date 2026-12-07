import Proofs.ComponentLeafLinks

/-! Project through edges by transporting their old frontier endpoints. -/

namespace Jones.ComponentFrontier

/-- The through edges of a row in the listed columns. -/
def throughLinks (r : Nat) (cols : List Nat) : List Edge :=
  cols.map fun j => ((r,j),(r+1,j))

/-- The fresh vertices at the ends of the listed through edges. -/
def throughLeaves (r : Nat) (cols : List Nat) : Components :=
  cols.map fun j => [(r+1,j)]

private def childAt (r : Nat) (cols : List Nat) (v : Vertex) : List Vertex :=
  if v.1 = r ∧ v.2 ∈ cols then [(r+1,v.2)] else []

/-- Retain a vertex at the top or new boundary, and carry any through edge forward. -/
def throughVertex (r : Nat) (cols : List Nat) (v : Vertex) : List Vertex :=
  (if keepAfter r v then [v] else []) ++ childAt r cols v

theorem throughVertex_top_first (cols : List Nat) (j : Nat) :
    throughVertex 0 cols (0,j) = if j ∈ cols then [(0,j),(1,j)] else [(0,j)] := by
  by_cases h : j ∈ cols <;> simp [throughVertex,childAt,keepAfter,h]

theorem throughVertex_top (hr : 0 < r) (cols : List Nat) (j : Nat) :
    throughVertex r cols (0,j) = [(0,j)] := by
  simp [throughVertex,childAt,keepAfter,Nat.ne_of_lt hr]

theorem throughVertex_bottom (hr : 0 < r) (cols : List Nat) (j : Nat) :
    throughVertex r cols (r,j) = if j ∈ cols then [(r+1,j)] else [] := by
  simp [throughVertex,childAt,keepAfter,Nat.ne_of_gt hr]

theorem throughVertex_fresh (r : Nat) (cols : List Nat) (j : Nat) :
    throughVertex r cols (r+1,j) = [(r+1,j)] := by
  simp [throughVertex,childAt,keepAfter]

private theorem flatMap_interleave {α β : Type} (f g : α → List β) (xs : List α) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    calc
      List.Perm ((f x ++ g x) ++ xs.flatMap (fun x => f x ++ g x))
          ((f x ++ g x) ++ (xs.flatMap f ++ xs.flatMap g)) := ih.append_left _
      List.Perm _ ((f x ++ xs.flatMap f) ++ (g x ++ xs.flatMap g)) := by
        simpa only [List.append_assoc] using
          ((List.perm_append_comm (l₁ := g x) (l₂ := xs.flatMap f)).append_right (xs.flatMap g)).append_left (f x)

private theorem through_children (r : Nat) (cols : List Nat) (c : List Vertex)
    (hn : cols.Nodup) (hc : c.Nodup) :
    (((throughLinks r cols).filter fun e => e.1 ∈ c).map Prod.snd).Perm (c.flatMap (childAt r cols)) := by
  let source (j : Nat) := (r,j) ∈ c
  let selected (v : Vertex) := v.1 = r ∧ v.2 ∈ cols
  have left : ((throughLinks r cols).filter fun e => e.1 ∈ c).map Prod.snd =
      (cols.filter fun j => source j).map fun j => (r+1,j) := by
    simp [throughLinks,List.filter_map,List.map_map,Function.comp_def,source]
  have right : c.flatMap (childAt r cols) =
      (c.filter fun v => selected v).map fun v => (r+1,v.2) := by
    clear left source hc
    induction c with
    | nil => rfl
    | cons v c ih =>
      by_cases h : v.1 = r ∧ v.2 ∈ cols <;> simp [childAt,selected,h,ih]
  rw [left,right]
  have nl : ((cols.filter fun j => source j).map fun j => (r+1,j)).Nodup :=
    (hn.filter _).map _ (fun j k distinct eq => distinct (congrArg Prod.snd eq))
  have nr : ((c.filter fun v => selected v).map fun v => (r+1,v.2)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (hc.filter _).imp_of_mem
    intro x y hx hy distinct eq
    have hx' : x.1 = r := (of_decide_eq_true (List.mem_filter.mp hx).2 : selected x).1
    have hy' : y.1 = r := (of_decide_eq_true (List.mem_filter.mp hy).2 : selected y).1
    have colsEq := congrArg (fun v : Vertex => v.2) eq
    exact distinct (Prod.ext (hx'.trans hy'.symm) colsEq)
  apply (List.perm_ext_iff_of_nodup nl nr).mpr
  intro v
  simp only [List.mem_map,List.mem_filter,decide_eq_true_eq,source,selected]
  constructor
  · rintro ⟨i,⟨hi,hc⟩,rfl⟩
    exact ⟨(r,i),⟨hc,rfl,hi⟩,rfl⟩
  · rintro ⟨⟨row,i⟩,⟨hc,rfl,hi⟩,rfl⟩
    exact ⟨i,⟨hi,hc⟩,rfl⟩

private theorem through_keepChildren (r : Nat) (cols : List Nat) (c : List Vertex) :
    (((throughLinks r cols).filter fun e => e.1 ∈ c).map Prod.snd).filter (keepAfter r) =
      ((throughLinks r cols).filter fun e => e.1 ∈ c).map Prod.snd := by
  apply List.filter_eq_self.mpr
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
  simp [keepAfter]

private theorem through_vertexList (r : Nat) (cols : List Nat) (c : List Vertex)
    (hn : cols.Nodup) (hc : c.Nodup) :
    ((c ++ ((throughLinks r cols).filter fun e => e.1 ∈ c).map Prod.snd).filter (keepAfter r)).Perm
      (c.flatMap (throughVertex r cols)) := by
  rw [List.filter_append,through_keepChildren]
  have kept : c.flatMap (fun v => if keepAfter r v then [v] else []) = c.filter (keepAfter r) := by
    clear hc
    induction c with
    | nil => rfl
    | cons v c ih => cases h : keepAfter r v <;> simp [h,ih]
  have interleave := flatMap_interleave (fun v => if keepAfter r v then [v] else []) (childAt r cols) c
  rw [kept] at interleave
  exact ((through_children r cols c hn hc).append_left _).trans interleave.symm

/-- Folding the through edges and projecting has the same layout as transporting each old vertex. -/
theorem project_through (r : Nat) (cols : List Nat) (cs : Components) (hn : cols.Nodup)
    (hc : cs.flatten.Nodup) (parents : ∀ j ∈ cols, (r,j) ∈ cs.flatten)
    (fresh : ∀ j ∈ cols, (r+1,j) ∉ cs.flatten) :
    LayoutEq (project (keepAfter r) ((throughLinks r cols).foldl joinComponents (cs ++ throughLeaves r cols)))
      (cs.map (List.flatMap (throughVertex r cols))) := by
  have step := fold_attach_leaves (throughLinks r cols) cs hc
    (fun e he => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he; exact parents i hi)
    (fun e he => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he; exact fresh i hi)
    (by
      simp only [throughLinks,List.map_map,Function.comp_def]
      exact hn.map _ (fun j k distinct eq => distinct (congrArg Prod.snd eq)))
  rw [show (throughLinks r cols).map (fun e => [e.2]) = throughLeaves r cols by
    simp [throughLinks,throughLeaves,List.map_map,Function.comp_def]] at step
  refine (step.project (keepAfter r)).trans ?_
  simp only [project,List.map_map,Function.comp_def]
  apply LayoutEq.of_componentMap
  intro c hm
  apply through_vertexList r cols c hn
  exact ((List.sublist_flatten_of_mem hm).nodup hc)

end Jones.ComponentFrontier
