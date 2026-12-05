import Proofs.ClosureRowEdges
import Proofs.DegreeTwoCut
import Proofs.SmoothingBlockReduction

/-!
# Three reconnections of a braid row

Removing the active pair leaves four degree-one terminals.
The vertical, crossed, and cap-and-cup routings reconnect these
terminals in the three possible ways.
-/

namespace Jones.ResolutionThreeRoutings

open ClosureRowEdges ComponentGraph ComponentGraph.DegreeTwo DirectedCutComponents ResolutionComponents
open SmoothingBlockReduction (openEdges openEdges_append closeEdges)

private def restRow (r : Nat) (i : Fin n) : List Edge :=
  ((List.range (n+1)).filter fun c => c != i.val && c != i.val+1).map (through r)

private theorem row_parts (r : Nat) (i : Fin n) (routing : Routing) :
    rowEdges r i routing = localPair r i.val routing ++ restRow r i := rfl

private theorem degree_deg_perm {left right : List Edge} (perm : left.Perm right) (v : Vertex) :
    degree left v = degree right v := by
  simpa only [degree, endpoints, List.flatMap_def] using ((perm.map (fun e => [e.1,e.2])).flatten).count_eq v

private theorem degree_columns (cs : List Nat) (r s t c : Nat) :
    degree (cs.map fun d => ((r,d),(s,d))) (t,c) =
      (if t = r then cs.count c else 0) + (if t = s then cs.count c else 0) := by
  induction cs with
  | nil => simp
  | cons d cs ih =>
    change degree ([((r,d),(s,d))] ++ cs.map (fun d => ((r,d),(s,d)))) (t,c) = _
    rw [degree_append, ih]
    change ([(r,d),(s,d)] : List Vertex).count (t,c) +
      ((if t = r then cs.count c else 0) + (if t = s then cs.count c else 0)) = _
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq]
    simp only [show (r = t ∧ d = c) ↔ (t = r ∧ d = c) by omega,
      show (s = t ∧ d = c) ↔ (t = s ∧ d = c) by omega]
    have splitSum (p : Prop) [Decidable p] :
        (if p then cs.count c + (if d = c then 1 else 0) else 0) =
          (if p then cs.count c else 0) + (if p ∧ d = c then 1 else 0) := by
      by_cases h : p <;> simp [h]
    rw [splitSum (t = r), splitSum (t = s)]
    omega

private theorem degree_pair (r i : Nat) (route : Routing) (v : Vertex) :
    degree (localPair r i route) v = degree ([i,i+1].map (through r)) v := by
  cases route <;> simp only [degree, endpoints, localPair, through, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.count_cons] <;> omega

private theorem full_columns (i : Fin n) :
    ([i.val,i.val+1] ++ (List.range (n+1)).filter (fun c => c != i.val && c != i.val+1)).Perm
      (List.range (n+1)) := by
  have hn := i.isLt
  have left : ([i.val,i.val+1] ++
      (List.range (n+1)).filter (fun c => c != i.val && c != i.val+1)).Nodup := by
    refine List.nodup_append.mpr ⟨by simp, List.nodup_range.filter _, ?_⟩
    intro x hx y hy eq
    subst y
    have outside := (List.mem_filter.mp hy).2
    simp only [Bool.and_eq_true, bne_iff_ne] at outside
    rcases (show x = i.val ∨ x = i.val+1 from by simpa using hx) with eq | eq
    · exact outside.1 eq
    · exact outside.2 eq
  apply (List.perm_ext_iff_of_nodup left List.nodup_range).mpr
  intro c
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filter, List.mem_range,
    Bool.and_eq_true, bne_iff_ne]
  omega

private theorem degree_row (r : Nat) (i : Fin n) (route : Routing) (t c : Nat) :
    degree (rowEdges r i route) (t,c) =
      (if c ≤ n then
        (if t = r then 1 else 0) + (if t = r+1 then 1 else 0) else 0) := by
  rw [row_parts, degree_append, degree_pair]
  unfold restRow
  rw [← degree_append, ← List.map_append]
  rw [degree_deg_perm ((full_columns i).map (through r)) (t,c)]
  change degree ((List.range (n+1)).map fun d => ((r,d),(r+1,d))) (t,c) = _
  rw [degree_columns]
  by_cases hc : c ≤ n
  · have one : (List.range (n+1)).count c = 1 :=
      List.nodup_iff_count_of_mem.mp List.nodup_range c (List.mem_range.mpr (by omega))
    simp [hc,one]
  · have zero := List.count_eq_zero_of_not_mem (l := List.range (n+1)) (a := c)
      (by simp; omega)
    simp [hc,zero]

private theorem indicator_union (p q : Prop) [Decidable p] [Decidable q]
    (disjoint : ¬ (p ∧ q)) :
    (if p then 1 else 0) + (if q then 1 else 0) = (if p ∨ q then 1 else 0 : Nat) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

private theorem degree_open (r : Nat) (rs : Rows n) (t c : Nat) :
    degree (openEdges r rs) (t,c) =
      if c ≤ n then
        (if r ≤ t ∧ t < r + rs.length then 1 else 0) +
        (if r < t ∧ t ≤ r + rs.length then 1 else 0)
      else 0 := by
  induction rs generalizing r with
  | nil => simp [openEdges, show ¬ (r ≤ t ∧ t < r) by omega, show ¬ (r < t ∧ t ≤ r) by omega]
  | cons row rest ih =>
    change degree (rowEdges r row.1 row.2 ++ openEdges (r+1) rest) (t,c) = _
    rw [degree_append, degree_row, ih]
    simp only [List.length_cons]
    by_cases hc : c ≤ n
    · simp only [hc, ite_true]
      have a : (r ≤ t ∧ t < r + (rest.length+1)) ↔ t = r ∨ (r+1 ≤ t ∧ t < r+1+rest.length) := by omega
      have b : (r < t ∧ t ≤ r + (rest.length+1)) ↔ t = r+1 ∨ (r+1 < t ∧ t ≤ r+1+rest.length) := by omega
      rw [Nat.add_add_add_comm,
        indicator_union (t = r) (r+1 ≤ t ∧ t < r+1+rest.length) (by omega),
        indicator_union (t = r+1) (r+1 < t ∧ t ≤ r+1+rest.length) (by omega)]
      simp only [← a, ← b]
    · simp [hc]

private theorem degree_closed (rs : Rows n) {v : Vertex} (hv : v ∈ closedVertices n rs.length) :
    degree (closedEdges rs) v = 2 := by
  obtain ⟨t,c⟩ := v
  obtain ⟨ht,hc⟩ := mem_closedVertices.mp hv
  change degree (openEdges 0 rs ++ closeEdges n rs.length) (t,c) = 2
  rw [degree_append, degree_open, closeEdges, degree_columns]
  change t ≤ rs.length at ht
  change c ≤ n at hc
  have one : (List.range (n+1)).count c = 1 :=
    List.nodup_iff_count_of_mem.mp List.nodup_range c (List.mem_range.mpr (by omega))
  simp only [hc, one, ite_true, Nat.zero_le, true_and, Nat.zero_add]
  split <;> split <;> split <;> split <;> omega

private def outsidePair (u v : Rows n) (i : Fin n) : List Edge :=
  openEdges 0 u ++ restRow u.length i ++ openEdges (u.length+1) v ++ closeEdges n (u.length+1+v.length)

private theorem reconnects (u v : Rows n) (i : Fin n) (route : Routing) :
    (closedEdges (u ++ (i,route) :: v)).Perm (outsidePair u v i ++ localPair u.length i.val route) := by
  change (openEdges 0 (u ++ (i,route) :: v) ++ closeEdges n (u ++ (i,route) :: v).length).Perm _
  rw [openEdges_append, Nat.zero_add]
  have length : (u ++ (i,route) :: v).length = u.length+1+v.length := by simp; omega
  rw [length]
  change ((openEdges 0 u ++ (rowEdges u.length i route ++ openEdges (u.length+1) v)) ++
    closeEdges n (u.length+1+v.length)).Perm _
  rw [row_parts]
  simp only [outsidePair, List.append_assoc]
  apply List.Perm.append_left
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := localPair u.length i.val route)
      (l₂ := restRow u.length i ++ openEdges (u.length+1) v ++ closeEdges n (u.length+1+v.length)))

private def terminals (r i : Nat) : List Vertex :=
  [(r,i),(r,i+1),(r+1,i),(r+1,i+1)]

private theorem terminals_nodup (r i : Nat) : (terminals r i).Nodup := by
  simp [terminals, Prod.mk.injEq]

private theorem terminals_fit (u v : Rows n) (i : Fin n) :
    terminals u.length i.val ⊆ closedVertices n (u ++ (i,.vertical) :: v).length := by
  intro x hx
  have bound := i.isLt
  simp only [terminals, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp only [mem_closedVertices, List.length_append, List.length_cons] <;> omega

private theorem degrees_of_pair (r i : Nat) (route : Routing) (x : Vertex) :
    degree (localPair r i route) x = if x ∈ terminals r i then 1 else 0 := by
  rw [degree_pair]
  have p : (endpoints ([i,i+1].map (through r))).Perm (terminals r i) := by
    change ([(r,i),(r+1,i),(r,i+1),(r+1,i+1)] : List Vertex).Perm _
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  exact (p.count_eq x).trans (terminals_nodup r i).count

private theorem outside_valid (u v : Rows n) (i : Fin n) :
    ∀ e ∈ outsidePair u v i,
      e.1 ∈ closedVertices n (u ++ (i,.vertical) :: v).length ∧
        e.2 ∈ closedVertices n (u ++ (i,.vertical) :: v).length := by
  intro e he
  exact closedEdges_endpoints ((reconnects u v i .vertical).mem_iff.mpr (List.mem_append_left _ he))

private theorem outside_degree (u v : Rows n) (i : Fin n) :
    ∀ x ∈ closedVertices n (u ++ (i,.vertical) :: v).length,
      degree (outsidePair u v i) x = if x ∈ terminals u.length i.val then 1 else 2 := by
  intro x hx
  have sum : degree (outsidePair u v i ++ localPair u.length i.val .vertical) x = 2 :=
    (degree_deg_perm (reconnects u v i .vertical).symm x).trans (degree_closed _ hx)
  rw [degree_append, degrees_of_pair] at sum
  by_cases h : x ∈ terminals u.length i.val <;> simp only [h, ite_true, ite_false] at sum ⊢ <;> omega

private theorem count_reconnected (u v : Rows n) (i : Fin n) (routing : Routing) :
    componentCount (u ++ (i,routing) :: v) =
      graphComponentCount (closedVertices n (u ++ (i,.vertical) :: v).length)
        (outsidePair u v i ++ localPair u.length i.val routing) := by
  rw [← closedComponents_length]
  have len : (u ++ (i,routing) :: v).length = (u ++ (i,.vertical) :: v).length := by simp
  simpa only [closedComponents, graphComponentCount, len] using
    graphComponentCount_perm _ (closedVertices_nodup _ _) (fun _ => closedEdges_endpoints)
      (reconnects u v i routing)

/-- Among the three routings at a row in any closure context, one has
one additional circle and the other two have equal circle counts. -/
theorem three_counts (u v : Rows n) (i : Fin n) :
    let a := componentCount (u ++ (i,.vertical) :: v)
    let b := componentCount (u ++ (i,.capCup) :: v)
    let c := componentCount (u ++ (i,.crossed) :: v)
    (a = b+1 ∧ b = c) ∨ (b = a+1 ∧ a = c) ∨ (c = a+1 ∧ a = b) := by
  let vs := closedVertices n (u ++ (i,.vertical) :: v).length
  have counts := four_terminal_counts vs (outsidePair u v i)
    (u.length,i.val) (u.length,i.val+1) (u.length+1,i.val) (u.length+1,i.val+1)
    (closedVertices_nodup _ _) (terminals_nodup _ _) (outside_valid u v i)
    (outside_degree u v i) (terminals_fit u v i)
  dsimp only at counts ⊢
  rw [count_reconnected u v i .vertical, count_reconnected u v i .capCup, count_reconnected u v i .crossed]
  simp only [localPair, through, vs] at counts ⊢
  rcases counts with h | h | h
  · exact .inr (.inl h)
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr ⟨by omega, by omega⟩)

theorem componentCount_positive (rs : Rows n) : 0 < componentCount rs := by
  obtain ⟨c, hc, _⟩ := marked_vertex_unique_block rs
  rw [← closedComponents_length]
  exact List.length_pos_of_mem hc

/-- At `A = 1` the loop factor is `-2`. The two smoothing weights
sum to the negative weight of the crossed row. -/
theorem smoothing_weights_at_one (u v : Rows n) (i : Fin n) :
    (-2 : Int) ^ (componentCount (u ++ (i,.vertical) :: v) - 1) +
      (-2 : Int) ^ (componentCount (u ++ (i,.capCup) :: v) - 1) =
      -((-2 : Int) ^ (componentCount (u ++ (i,.crossed) :: v) - 1)) := by
  have heavy {a b : Nat} (h : a = b+1) (pos : 0 < b) :
      (-2 : Int) ^ (a-1) = -2 * (-2 : Int) ^ (b-1) := by
    rw [show a-1 = (b-1)+1 by omega, Int.pow_succ, Int.mul_comm]
  rcases three_counts u v i with ⟨h, eq⟩ | ⟨h, eq⟩ | ⟨h, eq⟩
  · rw [heavy h (componentCount_positive _), ← eq]
    omega
  · rw [heavy h (componentCount_positive _), ← eq]
    omega
  · rw [heavy h (componentCount_positive _), ← eq]
    omega

end Jones.ResolutionThreeRoutings
