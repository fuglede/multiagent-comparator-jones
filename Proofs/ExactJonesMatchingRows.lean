import Proofs.ExactJonesMatchingDiagram
import Proofs.MatchingThroughRow

/-! Vertical smoothing rows transport the existing matching. -/

namespace Jones.ExactEvaluator

open BoundaryMatchingTransfer ComponentFrontier
open ComponentGraph (singletons flatten_singletons join_flatten_perm)

/-- The through columns of a cap-cup row. -/
def bypassColumns (i : Fin n) : List Nat :=
  (List.range (n+1)).filter fun j => j != i.val && j != i.val+1

private def verticalColumns (i : Fin n) : List Nat := i.val :: (i.val+1) :: bypassColumns i

@[simp] theorem mem_bypassColumns (i : Fin n) (j : Nat) :
    j ∈ bypassColumns i ↔ j < n+1 ∧ j ≠ i.val ∧ j ≠ i.val+1 := by
  simp [bypassColumns]

theorem bypassColumns_nodup (i : Fin n) : (bypassColumns i).Nodup := List.nodup_range.filter _

private theorem mem_verticalColumns (i : Fin n) (j : Nat) : j ∈ verticalColumns i ↔ j < n+1 := by
  have h := i.isLt
  simp only [verticalColumns,List.mem_cons,mem_bypassColumns]
  omega

private theorem verticalColumns_nodup (i : Fin n) : (verticalColumns i).Nodup := by
  simp [verticalColumns,List.nodup_cons,bypassColumns_nodup]

private theorem verticalColumns_perm (i : Fin n) : (verticalColumns i).Perm (List.range (n+1)) := by
  apply (List.perm_ext_iff_of_nodup (verticalColumns_nodup i) List.nodup_range).mpr
  simp [mem_verticalColumns]

private theorem vertical_edges (r : Nat) (i : Fin n) :
    rowEdges r i .vertical = throughLinks r (verticalColumns i) := rfl

private theorem frontier_verticalLeaves (r : Nat) (i : Fin n) :
    (frontier n (r+1)).Perm (throughLeaves r (verticalColumns i)) :=
  (verticalColumns_perm i).symm.map _

theorem frontier_cap_split (r : Nat) (i : Fin n) :
    (frontier n r).Perm ([(r,i.val)] :: [(r,i.val+1)] ::
      (bypassColumns i).map (fun j => [(r,j)])) :=
  (verticalColumns_perm i).symm.map _

theorem frontier_flatten (n r : Nat) : (frontier n r).flatten = (List.range (n+1)).map fun j => (r,j) := by
  simpa only [frontier,singletons,List.map_map,Function.comp_def] using
    flatten_singletons ((List.range (n+1)).map fun j => (r,j))

private theorem throughVertex_zero (cols : List Nat) (j : Nat) (hj : j ∈ cols) :
    throughVertex 0 cols (0,j) = [(0,j),(1,j)] := by
  simp [throughVertex_top_first,hj]

private theorem throughVertex_matching (hr : 0 < r) (cols : List Nat) (width : Nat)
    (covered : ∀ j < width, j ∈ cols) (i : Nat) (hi : i < 2*width) :
    throughVertex r cols (matchingVertex width r i) = [matchingVertex width (r+1) i] := by
  by_cases top : i < width
  · simp [matchingVertex,matchingEndpoint,top,throughVertex_top hr]
  · have col : i-width < width := by omega
    simp [matchingVertex,matchingEndpoint,top,throughVertex_bottom hr,covered _ col]

/-- The first vertical row connects corresponding columns of the two boundaries. -/
theorem matching_first_vertical (i : Fin n) :
    LayoutEq (advance n 0 i .vertical (frontier n 0))
      (boundary 1 (matchingDiagram (n+1) (identityMatching (n+1)))) := by
  let cols := verticalColumns i
  have distinct : (frontier n 0).flatten.Nodup := by
    rw [frontier_flatten]
    exact List.nodup_range.map _ (fun j k distinct eq => distinct (congrArg Prod.snd eq))
  have parents (j : Nat) (hj : j ∈ cols) : (0,j) ∈ (frontier n 0).flatten := by
    rw [frontier_flatten]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr ((mem_verticalColumns i j).mp hj),rfl⟩
  have fresh (j : Nat) (_hj : j ∈ cols) : (1,j) ∉ (frontier n 0).flatten := by
    rw [frontier_flatten]
    simp
  have stage := project_through 0 cols (frontier n 0) (verticalColumns_nodup i) distinct parents fresh
  have result := ((((LayoutEq.refl (frontier n 0)).append
    (LayoutEq.of_perm (frontier_verticalLeaves 0 i))).fold (throughLinks 0 cols)).project (keepAfter 0)).trans stage
  have finish : (frontier n 0).map (List.flatMap (throughVertex 0 cols)) =
      boundary 1 (matchingDiagram (n+1) (identityMatching (n+1))) := by
    rw [boundary_matchingDiagram,pairRows_identity]
    simp only [frontier,List.map_map,Function.comp_def,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil]
    apply List.map_inj_left.mpr
    intro j hj
    have bound := List.mem_range.mp hj
    have mem : j ∈ cols := (mem_verticalColumns i j).mpr bound
    have ge : ¬ n+1+j < n+1 := by omega
    simp [throughVertex_zero _ _ mem,matchingVertex,matchingEndpoint,bound,ge]
  rw [← finish]
  simpa only [advance,vertical_edges] using result

/-- At positive height a vertical row moves the current endpoints forward. -/
theorem matching_next_vertical (i : Fin n) (h : MatchingValid (n+1) m) (hr : 0 < r) :
    LayoutEq (advance n r i .vertical (boundary r (matchingDiagram (n+1) m)))
      (boundary (r+1) (matchingDiagram (n+1) m)) := by
  let cs := boundary r (matchingDiagram (n+1) m)
  let cols := verticalColumns i
  have covered (j : Nat) (hj : j < n+1) : j ∈ cols := (mem_verticalColumns i j).mpr hj
  have partition := matchingDiagram_partition h hr
  have distinct : cs.flatten.Nodup := partition.vertices.nodup_iff.mpr (matchingVertices_nodup (n+1) r hr)
  have parents (j : Nat) (hj : j ∈ cols) : (r,j) ∈ cs.flatten :=
    partition.vertices.mem_iff.mpr (mem_matchingVertices _ _ _ ((mem_verticalColumns i j).mp hj)).2
  have fresh (j : Nat) (_hj : j ∈ cols) : (r+1,j) ∉ cs.flatten := by
    intro hm
    obtain ⟨t,_,eq⟩ := List.mem_map.mp (partition.vertices.mem_iff.mp hm)
    have row := congrArg (fun v : Vertex => v.1) eq
    unfold matchingVertex matchingEndpoint at row
    split at row <;> simp at row
  have finish : cs.map (List.flatMap (throughVertex r cols)) = boundary (r+1) (matchingDiagram (n+1) m) := by
    dsimp [cs]
    rw [boundary_matchingDiagram,boundary_matchingDiagram,List.map_map]
    apply List.map_inj_left.mpr
    intro c hc
    have inRange (v : Nat) (hv : v ∈ c) : v < 2*(n+1) :=
      List.mem_range.mp ((pairRows_flatten_perm h).mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hv⟩))
    dsimp [Function.comp_def]
    clear hc
    induction c with
    | nil => rfl
    | cons v c ih =>
      simp only [List.flatMap_cons,List.map_cons,throughVertex_matching hr cols (n+1) covered v
          (inRange v List.mem_cons_self),ih (fun t ht => inRange t (List.mem_cons_of_mem _ ht)),List.singleton_append]
  rw [← finish]
  have stage := project_through r cols cs (verticalColumns_nodup i) distinct parents fresh
  have result := ((((LayoutEq.refl cs).append (LayoutEq.of_perm (frontier_verticalLeaves r i))).fold
    (throughLinks r cols)).project (keepAfter r)).trans stage
  simpa only [advance,vertical_edges] using result

/-- The two horizontal joins precede the through edges in a cap-cup row. -/
theorem project_cap_row (r : Nat) (i : Fin n) (cs : Components) (hn : cs.flatten.Nodup)
    (parents : ∀ j < n+1, (r,j) ∈ cs.flatten) (fresh : ∀ j, (r+1,j) ∉ cs.flatten) :
    let cap : Edge := ((r,i.val),(r,i.val+1))
    let cup := [(r+1,i.val),(r+1,i.val+1)]
    LayoutEq (advance n r i .capCup cs)
      (cup :: (joinComponents cs cap).map (List.flatMap (throughVertex r (bypassColumns i)))) := by
  let cols := bypassColumns i
  let cap : Edge := ((r,i.val),(r,i.val+1))
  let cupEdge : Edge := ((r+1,i.val),(r+1,i.val+1))
  let cup := [cupEdge.1,cupEdge.2]
  let old := joinComponents cs cap
  let loose : Components := [[cupEdge.1],[cupEdge.2]]
  let leaves := throughLeaves r cols
  have edgeList : rowEdges r i .capCup = cap :: cupEdge :: throughLinks r cols := rfl
  have leavesPerm : (frontier n (r+1)).Perm (loose ++ leaves) := frontier_verticalLeaves r i
  have disjointCap (j : Nat) : (r,j) ∉ (loose ++ leaves).flatten := by
    rw [List.flatten_append,List.mem_append]
    rintro (hm | hm)
    · simp [loose,cupEdge] at hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hm
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
      simp at hm
  have oldPerm : old.flatten.Perm cs.flatten := join_flatten_perm cs cap
  have freshOld (j : Nat) : (r+1,j) ∉ old.flatten := fun hm => fresh j (oldPerm.mem_iff.mp hm)
  have loosePerm : (old ++ (loose ++ leaves)).Perm (loose ++ (old ++ leaves)) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := old) (l₂ := loose)).append_right leaves
  have start := (LayoutEq.refl cs).append (LayoutEq.of_perm leavesPerm)
  have capDone := start.join cap
  have capJoin : joinComponents (cs ++ (loose ++ leaves)) cap = old ++ (loose ++ leaves) :=
    join_append_disjoint cs (loose ++ leaves) cap (disjointCap i.val) (disjointCap (i.val+1))
  rw [capJoin] at capDone
  have cupDone := (capDone.trans (LayoutEq.of_perm loosePerm)).join cupEdge
  have miss (j : Nat) (hj : j ∉ cols) : (r+1,j) ∉ (old ++ leaves).flatten := by
    simp only [List.flatten_append,List.mem_append]
    rintro (hm | hm)
    · exact freshOld j hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hm
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
      have eq : j = k := congrArg (fun v : Vertex => v.2) (List.mem_singleton.mp hm)
      exact hj (eq ▸ hk)
  have miss_a : i.val ∉ cols := by simp [cols]
  have miss_b : i.val+1 ∉ cols := by simp [cols]
  have cupJoin : joinComponents loose cupEdge = [cup] := by
    simp [joinComponents,List.partition_eq_filter_filter,loose,cup]
  rw [join_append_disjoint loose _ _ (miss _ miss_a) (miss _ miss_b),cupJoin,List.singleton_append,
    ← List.cons_append] at cupDone
  have distinct : (cup :: old).flatten.Nodup := by
    rw [List.flatten_cons,List.nodup_append]
    refine ⟨by simp [cup,cupEdge],oldPerm.nodup_iff.mpr hn,?_⟩
    intro v hv w hw eq
    subst w
    simp only [cup,List.mem_cons,List.mem_nil_iff,or_false] at hv
    rcases hv with rfl | rfl <;> exact freshOld _ hw
  have folParents (j : Nat) (hj : j ∈ cols) : (r,j) ∈ (cup :: old).flatten :=
    List.mem_append_right _ (oldPerm.mem_iff.mpr (parents j ((mem_bypassColumns i j).mp hj).1))
  have folFresh (j : Nat) (hj : j ∈ cols) : (r+1,j) ∉ (cup :: old).flatten := by
    rw [List.flatten_cons,List.mem_append]
    rintro (hmem | hmem)
    · have off := (mem_bypassColumns i j).mp hj
      simp [cup,cupEdge,off.2.1,off.2.2] at hmem
    · exact freshOld j hmem
  have throughDone := (cupDone.fold (throughLinks r cols)).project (keepAfter r)
  have step := throughDone.trans (project_through r cols (cup :: old) (bypassColumns_nodup i)
    distinct folParents folFresh)
  have afterCup : cup.flatMap (throughVertex r cols) = cup := by
    simp [cup,cupEdge,throughVertex_fresh]
  simpa only [advance,edgeList,List.foldl_cons,List.map_cons,afterCup] using step

end Jones.ExactEvaluator
