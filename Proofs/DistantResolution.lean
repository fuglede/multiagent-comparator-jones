import Proofs.ClosureRowEdges
import Proofs.GraphComponentProjection

/-!
# Commuting disjoint smoothing rows

Contract the intermediate vertices of two disjoint rows along the
vertical edge touching each vertex. The resulting graph has both
active pairs between the same two boundary rows. Reversing the row
order gives that same connectivity.
-/

namespace Jones.DistantResolution

open ComponentGraph DirectedCutComponents ResolutionComponents ClosureRowEdges

private def owns (i col : Nat) : Prop := col = i ∨ col = i + 1

private instance (i col : Nat) : Decidable (owns i col) := by
  unfold owns
  infer_instance

private theorem owns_separated {i j col : Nat} (apart : i+1 < j ∨ j+1 < i)
    (hi : owns i col) : ¬ owns j col := by
  unfold owns at *
  omega

private def project (r i : Nat) (x : Vertex) : Vertex :=
  if x.1 = r+1 then (if owns i x.2 then r+2 else r, x.2) else x

private def projectEdge (r i : Nat) (e : Edge) : Edge :=
  (project r i e.1, project r i e.2)

private def targetVertices (n m r : Nat) : List Vertex :=
  (closedVertices n m).filter (fun x => x.1 != r+1)

private theorem mem_targetVertices {n m r : Nat} {x : Vertex} :
    x ∈ targetVertices n m r ↔ x ∈ closedVertices n m ∧ x.1 ≠ r+1 := by
  simp [targetVertices]

private theorem project_fixed (r i : Nat) {v : Vertex} (h : v.1 ≠ r+1) :
    project r i v = v := by
  simp [project, h]

private theorem middle_of_owned (r i col : Nat) (h : owns i col) :
    project r i (r+1,col) = (r+2,col) := by
  simp [project, h]

private theorem middle_of_not_owned (r i col : Nat) (h : ¬ owns i col) :
    project r i (r+1,col) = (r,col) := by
  simp [project, h]

private theorem project_mem (n m r i : Nat) (hr : r+2 ≤ m)
    {x : Vertex} (hx : x ∈ closedVertices n m) :
    project r i x ∈ targetVertices n m r := by
  obtain ⟨t, col⟩ := x
  have hc := (mem_closedVertices.mp hx).2
  by_cases mid : t = r+1
  · subst t
    by_cases h : owns i col
    · rw [middle_of_owned r i col h, mem_targetVertices]
      exact ⟨mem_closedVertices.mpr ⟨hr, hc⟩, by simp⟩
    · rw [middle_of_not_owned r i col h, mem_targetVertices]
      exact ⟨mem_closedVertices.mpr ⟨by omega, hc⟩, by simp⟩
  · rw [project_fixed r i mid, mem_targetVertices]
    exact ⟨hx, mid⟩

private theorem block_length (u v : Rows n) (a b : Fin n × Routing) :
    (u ++ a :: b :: v).length = u.length + v.length + 2 := by
  simp
  omega

private theorem row_at_first (u v : Rows n) (a b : Fin n × Routing) :
    (u ++ a :: b :: v)[u.length]'(by simp) = a := by
  rw [List.getElem_append_right (as := u) (by omega)]
  simp

private theorem row_at_second (u v : Rows n) (a b : Fin n × Routing) :
    (u ++ a :: b :: v)[u.length+1]'(by simp) = b := by
  rw [List.getElem_append_right (as := u) (by omega)]
  simp

private theorem has_first_edge (u v : Rows n) (a b : Fin n × Routing)
    {e : Edge} (he : e ∈ rowEdges u.length a.1 a.2) :
    e ∈ closedEdges (u ++ a :: b :: v) := by
  apply has_row_edge _ (r := u.length) (by simp)
  rwa [row_at_first]

private theorem has_second_edge (u v : Rows n) (a b : Fin n × Routing)
    {e : Edge} (he : e ∈ rowEdges (u.length+1) b.1 b.2) :
    e ∈ closedEdges (u ++ a :: b :: v) := by
  apply has_row_edge _ (r := u.length+1) (by simp)
  rwa [row_at_second]

private theorem project_connected (u v : Rows n) (a b : Fin n × Routing)
    (apart : a.1.val+1 < b.1.val ∨ b.1.val+1 < a.1.val)
    {x : Vertex} (hx : x ∈ closedVertices n (u ++ a :: b :: v).length) :
    Connected (closedEdges (u ++ a :: b :: v)) x (project u.length a.1.val x) := by
  obtain ⟨t, col⟩ := x
  have hc : col ≤ n := (mem_closedVertices.mp hx).2
  by_cases mid : t = u.length+1
  · subst t
    by_cases hi : owns a.1.val col
    · rw [middle_of_owned u.length _ col hi]
      have h := owns_separated apart hi
      apply Connected.edge
      apply has_second_edge u v a b
      exact (row_mem_iff _ _ _).mpr (.inr ⟨col, hc,
        fun eq => h (.inl eq), fun eq => h (.inr eq), rfl⟩)
    · rw [middle_of_not_owned u.length _ col hi]
      apply Connected.symm
      apply Connected.edge
      apply has_first_edge u v a b
      exact (row_mem_iff _ _ _).mpr (.inr ⟨col, hc,
        fun eq => hi (.inl eq), fun eq => hi (.inr eq), rfl⟩)
  · rw [project_fixed _ _ mid]
    exact .refl _

private def projectedEdges (u v : Rows n) (a b : Fin n × Routing) : List Edge :=
  (closedEdges (u ++ a :: b :: v)).map (projectEdge u.length a.1.val)

private theorem projected_edges_valid (u v : Rows n) (a b : Fin n × Routing)
    (e : Edge) (he : e ∈ projectedEdges u v a b) :
    e.1 ∈ targetVertices n (u.length + v.length + 2) u.length ∧
    e.2 ∈ targetVertices n (u.length + v.length + 2) u.length := by
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
  obtain ⟨hx, hy⟩ := closedEdges_endpoints ho
  exact ⟨project_mem _ _ _ _ (by omega) (by simpa only [block_length] using hx),
    project_mem _ _ _ _ (by omega) (by simpa only [block_length] using hy)⟩

private theorem row_outside_pair (u v : Rows n) (a b : Fin n × Routing) (k : Nat)
    (bound : k < (u ++ a :: b :: v).length) (off₁ : k ≠ u.length) (off₂ : k ≠ u.length+1) :
    (u ++ a :: b :: v)[k] = (u ++ b :: a :: v)[k]'(by simpa only [block_length] using bound) := by
  by_cases h : k < u.length
  · rw [List.getElem_append_left (as := u) h, List.getElem_append_left (as := u) h]
  · have eq : k - u.length = (k - (u.length+2))+2 := by omega
    rw [List.getElem_append_right (as := u) (by omega),
      List.getElem_append_right (as := u) (by omega)]
    simp only [eq, List.getElem_cons_succ]

private def stretch (r : Nat) (e : Edge) : Edge :=
  ((if e.1.1 = r then r else r+2, e.1.2), (if e.2.1 = r then r else r+2, e.2.2))

private theorem first_pair_project (r i : Nat) (routing : Routing) :
    (localPair r i routing).map (projectEdge r i) = (localPair r i routing).map (stretch r) := by
  cases routing <;> simp [localPair, through, projectEdge, project, stretch, owns]

private theorem second_pair_project (r i j : Nat) (routing : Routing)
    (apart : i+1 < j ∨ j+1 < i) :
    (localPair (r+1) j routing).map (projectEdge r i) = (localPair r j routing).map (stretch r) := by
  have h₁ : ¬ owns i j := owns_separated apart.symm (.inl rfl)
  have h₂ : ¬ owns i (j+1) := owns_separated apart.symm (.inr rfl)
  cases routing <;> simp [localPair, through, projectEdge, project, stretch, h₁, h₂]

private theorem projected_first_pair (u v : Rows n) (a b : Fin n × Routing)
    {e : Edge} (he : e ∈ (localPair u.length a.1.val a.2).map (stretch u.length)) :
    e ∈ projectedEdges u v a b := by
  rw [← first_pair_project] at he
  obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp he
  exact List.mem_map_of_mem (has_first_edge u v a b ((row_mem_iff _ _ _).mpr (.inl hOld)))

private theorem projected_second_pair (u v : Rows n) (a b : Fin n × Routing)
    (apart : a.1.val+1 < b.1.val ∨ b.1.val+1 < a.1.val)
    {e : Edge} (he : e ∈ (localPair u.length b.1.val b.2).map (stretch u.length)) :
    e ∈ projectedEdges u v a b := by
  rw [← second_pair_project u.length a.1.val b.1.val b.2 apart] at he
  obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp he
  exact List.mem_map_of_mem (has_second_edge u v a b ((row_mem_iff _ _ _).mpr (.inl hOld)))

private theorem projected_first_through (r i col : Nat) (h : ¬ owns i col) :
    projectEdge r i (through r col) = ((r,col),(r,col)) := by
  simp [through, projectEdge, project, h]

private theorem projected_second_through_owned (r i col : Nat) (h : owns i col) :
    projectEdge r i (through (r+1) col) = ((r+2,col),(r+2,col)) := by
  simp [through, projectEdge, project, h]

private theorem projected_second_through_not_owned (r i col : Nat) (h : ¬ owns i col) :
    projectEdge r i (through (r+1) col) = ((r,col),(r+2,col)) := by
  simp [through, projectEdge, project, h]

private theorem project_edge_fixed (r i : Nat) (e : Edge)
    (h₁ : e.1.1 ≠ r+1) (h₂ : e.2.1 ≠ r+1) : projectEdge r i e = e :=
  Prod.ext (project_fixed _ _ h₁) (project_fixed _ _ h₂)

private theorem projected_edge_compatible (u v : Rows n) (a b : Fin n × Routing)
    (apart : a.1.val+1 < b.1.val ∨ b.1.val+1 < a.1.val)
    (e : Edge) (he : e ∈ projectedEdges u v a b) :
    Connected (projectedEdges u v b a) e.1 e.2 := by
  obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp he
  rcases (closed_edge_cases (u ++ a :: b :: v)).mp hOld with ⟨k, hk, row⟩ | ⟨col, hcol, rfl⟩
  · by_cases hf : k = u.length
    · subst k
      rw [row_at_first] at row
      rcases (row_mem_iff _ _ _).mp row with pair | ⟨col, _, h₁, h₂, rfl⟩
      · have member := List.mem_map_of_mem (f := projectEdge u.length a.1.val) pair
        rw [first_pair_project] at member
        exact .edge (projected_second_pair u v b a apart.symm member)
      · rw [projected_first_through _ _ _ (by exact fun h => h.elim h₁ h₂)]
        exact .refl _
    · by_cases hs : k = u.length+1
      · subst k
        rw [row_at_second] at row
        rcases (row_mem_iff _ _ _).mp row with pair | ⟨col, hc, h₁, h₂, rfl⟩
        · have member := List.mem_map_of_mem (f := projectEdge u.length a.1.val) pair
          rw [second_pair_project u.length a.1.val b.1.val b.2 apart] at member
          exact .edge (projected_first_pair u v b a member)
        · by_cases h : owns a.1.val col
          · rw [projected_second_through_owned _ _ _ h]
            exact .refl _
          · have other : ¬ owns b.1.val col := fun w => w.elim h₁ h₂
            have edgeOnRight : through (u.length+1) col ∈ closedEdges (u ++ b :: a :: v) :=
              has_second_edge u v b a ((row_mem_iff _ _ _).mpr
                (.inr ⟨col, hc, fun eq => h (.inl eq), fun eq => h (.inr eq), rfl⟩))
            have matching : projectEdge u.length a.1.val (through (u.length+1) col) =
                projectEdge u.length b.1.val (through (u.length+1) col) := by
              rw [projected_second_through_not_owned _ _ _ h,
                projected_second_through_not_owned _ _ _ other]
            rw [matching]
            exact .edge (List.mem_map_of_mem (f := projectEdge _ _) edgeOnRight)
      · have valid : k < (u ++ b :: a :: v).length := by simpa only [block_length] using hk
        have eq := row_outside_pair u v a b k hk hf hs
        have edgeOnRight : old ∈ closedEdges (u ++ b :: a :: v) :=
          has_row_edge _ valid (by simpa only [eq] using row)
        obtain ⟨first, _, second, _⟩ := row_edge_positions k _ _ row
        have off₁ : old.1.1 ≠ u.length+1 := by omega
        have off₂ : old.2.1 ≠ u.length+1 := by omega
        have matching : projectEdge u.length a.1.val old = projectEdge u.length b.1.val old :=
          (project_edge_fixed _ _ _ off₁ off₂).trans (project_edge_fixed _ _ _ off₁ off₂).symm
        rw [matching]
        exact .edge (List.mem_map_of_mem (f := projectEdge _ _) edgeOnRight)
  · have lens : (u ++ a :: b :: v).length = (u ++ b :: a :: v).length := by
      simp only [block_length]
    have member : closure (u ++ a :: b :: v).length col ∈ closedEdges (u ++ b :: a :: v) := by
      rw [lens]
      exact has_closure _ hcol
    have off₁ : (closure (u ++ a :: b :: v).length col).1.1 ≠ u.length+1 := by
      simp only [closure, block_length]
      omega
    have off₂ : (closure (u ++ a :: b :: v).length col).2.1 ≠ u.length+1 := by
      simp [closure]
    rw [project_edge_fixed _ _ _ off₁ off₂, ← project_edge_fixed u.length b.1.val _ off₁ off₂]
    exact .edge (List.mem_map_of_mem (f := projectEdge _ _) member)

private theorem count_projected (u v : Rows n) (a b : Fin n × Routing)
    (apart : a.1.val+1 < b.1.val ∨ b.1.val+1 < a.1.val) :
    graphComponentCount (closedVertices n (u ++ a :: b :: v).length) (closedEdges (u ++ a :: b :: v)) =
      graphComponentCount (targetVertices n (u.length + v.length + 2) u.length) (projectedEdges u v a b) := by
  refine graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _)
    ((closedVertices_nodup _ _).filter _) (fun _ => closedEdges_endpoints)
    (projected_edges_valid u v a b) (project u.length a.1.val) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact project_mem _ _ _ _ (by omega) (by simpa only [block_length] using hx)
  · intro y hy
    obtain ⟨grid, ne⟩ := mem_targetVertices.mp hy
    exact ⟨y, by simpa only [block_length] using grid, project_fixed _ _ ne⟩
  · intro x hx y hy same
    exact (project_connected u v a b apart hx).trans (same.symm ▸ (project_connected u v a b apart hy).symm)
  · intro e he
    exact .edge (List.mem_map_of_mem (f := projectEdge _ _) he)
  · intro e he
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
    obtain ⟨hx, hy⟩ := closedEdges_endpoints ho
    exact ⟨old.1, hx, old.2, hy, rfl, rfl, .edge ho⟩

/-- Two consecutive rows on disjoint generator columns give the same
circle count in either order, in any prefix and suffix. -/
theorem componentCount_commute (u v : Rows n) (a b : Fin n × Routing)
    (apart : a.1.val+1 < b.1.val ∨ b.1.val+1 < a.1.val) :
    componentCount (u ++ a :: b :: v) = componentCount (u ++ b :: a :: v) := by
  let vertices := targetVertices n (u.length + v.length + 2) u.length
  have nd : vertices.Nodup := (closedVertices_nodup _ _).filter _
  have projected := graphComponentCount_congr vertices (projectedEdges u v a b)
    (projectedEdges u v b a) nd (projected_edges_valid u v a b) (projected_edges_valid u v b a)
    (fun _ _ => ⟨Connected.map id _ _ (projected_edge_compatible u v a b apart),
      Connected.map id _ _ (projected_edge_compatible u v b a apart.symm)⟩)
  rw [← closedComponents_length, ← closedComponents_length]
  exact (count_projected u v a b apart).trans (projected.trans (count_projected u v b a apart.symm).symm)

end Jones.DistantResolution
