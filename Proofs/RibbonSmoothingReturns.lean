import Proofs.RibbonInterface
import Proofs.DisjointComponentCounts

/-! Identify the two ribbon return directions with oriented smoothings. -/

namespace Jones.RibbonGraph.SaddleTile

open SmoothingEmbedding (Rows routed)
open SmoothingOrientation
open ResolutionComponents (closedVertices mem_closedVertices closedVertices_nodup)
open ComponentGraph DirectedCutComponents
open Cylinder (dart point direction)

def tagRows (rows : Rows n) (selected : List (Fin rows.length)) (tag : Bool) : Rows n :=
  List.ofFn fun r => (rows[r.val].1, rows[r.val].2 !=
    (selected.contains r && (switchTag rows[r.val].1.val rows[r.val].2 == tag)))

@[simp] theorem tagRows_length (rows : Rows n) (selected : List (Fin rows.length)) (tag : Bool) :
    (tagRows rows selected tag).length = rows.length := by simp [tagRows]

theorem tagRows_at (rows : Rows n) (selected : List (Fin rows.length)) (tag : Bool) (r : Fin rows.length) :
    (tagRows rows selected tag)[r.val]? = some (rows[r.val].1, rows[r.val].2 !=
      (selected.contains r && (switchTag rows[r.val].1.val rows[r.val].2 == tag))) := by
  rw [List.getElem?_eq_getElem (by simp [r.isLt])]
  simp [tagRows]

/-- At each row interface use the dart pointing in the requested
direction relative to the alternating strand orientation. -/
def port (tag : Bool) (p : Vertex) : Vertex :=
  dart (3*p.1,p.2) (if (p.2%2 == 0) == tag then 1 else 3)

private def inPoint (tag : Bool) (r c : Nat) : Vertex :=
  if tag then source r c else target r c

private def outPoint (tag : Bool) (r c : Nat) : Vertex :=
  if tag then target r c else source r c

private theorem place_inward (r i : Nat) (bottom right : Bool) :
    place r i (inward bottom right) = port (inwardTag i bottom right)
      (inPoint (inwardTag i bottom right) r (i+if right then 1 else 0)) := by
  generalize he : i + (if right then 1 else 0) = c
  have tag : inwardTag i bottom right = ((c%2 == 0) != bottom) := by simp [inwardTag,he]
  by_cases even : c%2 = 0 <;> cases bottom <;>
    simp [tag,place,inward,inPoint,source,target,port,he,even,Nat.mul_add] <;> rfl

private theorem place_outward (r i : Nat) (bottom right : Bool) :
    place r i (outward bottom right) = port (outwardTag i bottom right)
      (outPoint (outwardTag i bottom right) r (i+if right then 1 else 0)) := by
  generalize he : i + (if right then 1 else 0) = c
  have tag : outwardTag i bottom right = ((c%2 == 0) == bottom) := by simp [outwardTag,he]
  by_cases even : c%2 = 0 <;> cases bottom <;>
    simp [tag,place,outward,outPoint,source,target,port,he,even,Nat.mul_add] <;> rfl

private theorem active_exchange (i : Nat) (cap right : Bool) :
    (i + if (if cap then !right else right) then 1 else 0) =
      if cap then exchange i (i + if right then 1 else 0) else (i + if right then 1 else 0) := by
  cases cap <;> cases right <;> simp [exchange]

private theorem active_return {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) (bottom right : Bool) :
    let i := rows[r.val].1.val
    let c := i + if right then 1 else 0
    let tag := inwardTag i bottom right
    let cap := rows[r.val].2 != (selected.contains r && (switchTag i rows[r.val].2 == tag))
    returned rows selected (port tag (inPoint tag r.val c)) =
      port tag (outPoint tag r.val (if cap then exchange i c else c)) := by
  dsimp only
  let i := rows[r.val].1.val
  let tag := inwardTag i bottom right
  let turnback := effectiveCap rows[r.val].2 (selected.contains r) bottom right
  have capEq : turnback = (rows[r.val].2 !=
      (selected.contains r && (switchTag i rows[r.val].2 == tag))) := by
    change effectiveCap rows[r.val].2 (selected.contains r) bottom right = _
    rw [effectiveCap_tag i]
    change (if selected.contains r && (tag == switchTag i rows[r.val].2) then !rows[r.val].2 else rows[r.val].2) = _
    have same : (tag == switchTag i rows[r.val].2) = (switchTag i rows[r.val].2 == tag) := BEq.comm
    rw [same]
    generalize (selected.contains r && (switchTag i rows[r.val].2 == tag)) = flag
    cases flag <;> cases rows[r.val].2 <;> rfl
  change returned rows selected (port tag (inPoint tag r.val (i+if right then 1 else 0))) =
    port tag (outPoint tag r.val
      (if rows[r.val].2 != (selected.contains r && (switchTag i rows[r.val].2 == tag))
        then exchange i (i+if right then 1 else 0) else i+if right then 1 else 0))
  rw [← place_inward, ← capEq]
  have step := returned_of_visit (grid_firstReturn_active nd r bottom right)
  change returned rows selected (place r.val i (inward bottom right)) =
    place r.val i (routeOut turnback bottom right) at step
  rw [step]
  have exit : routeOut turnback bottom right =
      outward (if turnback then bottom else !bottom) (if turnback then !right else right) := by
    cases turnback <;> rfl
  rw [exit, place_outward, route_preserves_tag, active_exchange]

private theorem away_return {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) {c : Nat} (col : c ≤ n) (left : c ≠ rows[r.val].1.val)
    (right : c ≠ rows[r.val].1.val+1) (bottom : Bool) :
    let tag := inwardTag c bottom false
    returned rows selected (port tag (inPoint tag r.val c)) = port tag (outPoint tag r.val c) := by
  dsimp only
  have start : placeColumn r.val c (inward bottom false) = place r.val c (inward bottom false) := by
    cases bottom <;> rfl
  have finish : placeColumn r.val c (outward (!bottom) false) = place r.val c (outward (!bottom) false) := by
    cases bottom <;> rfl
  have before := place_inward r.val c bottom false
  have after := place_outward r.val c (!bottom) false
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at before after
  have tag : outwardTag c (!bottom) false = inwardTag c bottom false :=
    route_preserves_tag c false bottom false
  rw [← before,← start,returned_of_visit (grid_firstReturn_away nd r col left right bottom),finish,after,tag]

theorem returned_row {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (r : Fin rows.length) {c : Nat} (col : c ≤ n) (tag : Bool) :
    let i := rows[r.val].1.val
    let cap := rows[r.val].2 != (selected.contains r && (switchTag i rows[r.val].2 == tag))
    returned rows selected (port tag (inPoint tag r.val c)) =
      port tag (outPoint tag r.val (if cap then exchange i c else c)) := by
  let bottom := (c%2 == 0) != tag
  have htag : inwardTag c bottom false = tag := by
    unfold inwardTag bottom
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    cases (c%2 == 0) <;> cases tag <;> rfl
  dsimp only
  by_cases left : c = rows[r.val].1.val
  · have step := active_return nd r bottom false
    rw [left] at htag
    rw [left]
    dsimp only at step
    simpa [htag] using step
  by_cases right : c = rows[r.val].1.val+1
  · have step := active_return nd r bottom true
    have same : inwardTag rows[r.val].1.val bottom true = inwardTag c bottom false := by simp [inwardTag,right]
    dsimp only at step
    rw [same,htag] at step
    simpa [right] using step
  · have step := away_return nd r col left right bottom
    rw [htag] at step
    simpa [exchange,left,right] using step

private theorem cap_column_involutive (i c : Nat) (cap : Bool) :
    (if cap then exchange i (if cap then exchange i c else c) else (if cap then exchange i c else c)) = c := by
  cases cap <;> simp [exchange_involutive]

private theorem returned_slot {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (tag : Bool) (slot : Vertex) (hs : InGrid n rows.length slot) :
    let rs := tagRows rows selected tag
    returned rows selected (port tag (if tag then tail rs.length slot else head rs slot)) =
      port tag (if tag then head rs slot else tail rs.length slot) := by
  rcases slot with ⟨r,c⟩
  let rs := tagRows rows selected tag
  have length : rs.length = rows.length := tagRows_length _ _ _
  have row : r ≤ rows.length := hs.1
  have col : c ≤ n := hs.2
  by_cases ordinary : r < rows.length
  · let j : Fin rows.length := ⟨r,ordinary⟩
    let i := rows[j.val].1
    let cap := rows[j.val].2 != (selected.contains j && (switchTag i.val rows[j.val].2 == tag))
    let d := if cap then exchange i.val c else c
    have rd : rs[r]? = some (i,cap) := tagRows_at _ _ _ j
    have edge := slot_at_row rs r c i cap rd
    have ht : tail rs.length (r,c) = source r c := congrArg Prod.fst edge
    have hh : head rs (r,c) = target r d := congrArg Prod.snd edge
    change returned rows selected (port tag (if tag then tail rs.length (r,c) else head rs (r,c))) =
      port tag (if tag then head rs (r,c) else tail rs.length (r,c))
    rw [ht,hh]
    cases htTag : tag
    · have bounded : d ≤ n := by
        cases hc : cap
        · simpa [d,hc] using col
        · simpa [d,hc] using exchange_in_range i.isLt col
      have step := returned_row nd j bounded false
      have capSpec : (rows[j.val].2 != (selected.contains j && (switchTag i.val rows[j.val].2 == false))) = cap := by
        simp only [cap,htTag]
      dsimp only at step
      change returned rows selected (port false (target r d)) =
        port false (source r (if rows[j.val].2 != (selected.contains j &&
          (switchTag i.val rows[j.val].2 == false)) then exchange i.val d else d)) at step
      have twice : (if cap then exchange i.val d else d) = c := cap_column_involutive _ _ _
      rw [capSpec, twice] at step
      exact step
    · have step := returned_row nd j col true
      have capSpec : (rows[j.val].2 != (selected.contains j && (switchTag i.val rows[j.val].2 == true))) = cap := by
        simp only [cap,htTag]
      dsimp only at step
      change returned rows selected (port true (source r c)) =
        port true (target r (if rows[j.val].2 != (selected.contains j &&
          (switchTag i.val rows[j.val].2 == true)) then exchange i.val c else c)) at step
      rw [capSpec] at step
      exact step
  · have eq : r = rows.length := by omega
    subst r
    have seam := slot_at_closure rs c
    rw [length] at seam
    obtain ⟨down,up⟩ := grid_firstReturn_seam nd col
    change returned rows selected (port tag (if tag then tail rs.length (rows.length,c) else head rs (rows.length,c))) =
      port tag (if tag then head rs (rows.length,c) else tail rs.length (rows.length,c))
    rw [length]
    by_cases even : c%2 = 0
    · simp [even] at seam
      rw [seam.1,seam.2]
      cases tag
      · simpa [port,even] using returned_of_visit up
      · simpa [port,even] using returned_of_visit down
    · simp [even] at seam
      rw [seam.1,seam.2]
      cases tag
      · simpa [port,even] using returned_of_visit down
      · simpa [port,even] using returned_of_visit up

/-- On the agreeing tags first return is the smoothing successor, and
on the opposite tags it is the predecessor of the other smoothing. -/
theorem returned_port {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (tag : Bool) {p : Vertex} (hp : InGrid n rows.length p) :
    let rs := tagRows rows selected tag
    returned rows selected (port tag p) =
      port tag (if tag then successor rs p else predecessor rs p) := by
  let rs := tagRows rows selected tag
  have length : rs.length = rows.length := tagRows_length _ _ _
  have valid : InGrid n rs.length p := by simpa only [length] using hp
  cases tag
  · have prev := predecessor_in_grid rs valid
    obtain ⟨slot,hs,hEq⟩ := exists_slot_tail prev
    have headEq : head rs slot = p := by
      rw [← successor_at_slot rs hs, hEq, successor_predecessor rs valid]
    have step := returned_slot nd false slot (by simpa only [length] using hs)
    simp only [Bool.false_eq_true, ite_false] at step
    change returned rows selected (port false (head rs slot)) = port false (tail rs.length slot) at step
    rw [headEq,hEq] at step
    exact step
  · obtain ⟨slot,hs,hEq⟩ := exists_slot_tail valid
    have headEq : head rs slot = successor rs p := by rw [← successor_at_slot rs hs,hEq]
    have step := returned_slot nd true slot (by simpa only [length] using hs)
    simp only [ite_true] at step
    change returned rows selected (port true (tail rs.length slot)) = port true (head rs slot) at step
    rw [headEq,hEq] at step
    exact step

def unport (a : Vertex) : Vertex := ((point a).1/3,(point a).2)

@[simp] theorem unport_port (tag : Bool) (p : Vertex) : unport (port tag p) = p := by
  have bearing : (if (p.2%2 == 0) == tag then 1 else 3) < 4 := by split <;> decide
  unfold unport port
  rw [Cylinder.point_dart _ bearing]
  apply Prod.ext
  · simp
  · rfl

private theorem port_injective (tag : Bool) : Function.Injective (port tag) := by
  intro p q eq
  have h := congrArg unport eq
  simpa only [unport_port] using h

private theorem ports_disjoint (p q : Vertex) : port true p ≠ port false q := by
  intro eq
  have same : p = q := by simpa only [unport_port] using congrArg unport eq
  subst q
  have bearing := congrArg direction eq
  by_cases even : p.2%2 = 0 <;> simp [port,even] at bearing

private theorem port_mem {n m : Nat} {p : Vertex} (hp : p ∈ closedVertices n m) (tag : Bool) :
    port tag p ∈ interfaceDarts n m := by
  obtain ⟨row,col⟩ := mem_closedVertices.mp hp
  have rem : (3*p.1)%3 = 0 := by omega
  unfold port
  split <;> rename_i eq
  all_goals
    apply List.mem_filter.mpr
    refine ⟨Cylinder.dart_mem (by omega) col (by decide), ?_⟩
    simp [gridInterface,rem]

private theorem port_exists {n m : Nat} {a : Vertex} (mem : a ∈ interfaceDarts n m) :
    ∃ p ∈ closedVertices n m, ∃ tag, port tag p = a := by
  obtain ⟨valid,mark⟩ := List.mem_filter.mp mem
  obtain ⟨row,col⟩ := Cylinder.mem_darts.mp valid
  have marked : (point a).1%3 = 0 ∧ (direction a = 1 ∨ direction a = 3) := by simpa [gridInterface] using mark
  let p := unport a
  have hp : p ∈ closedVertices n m := mem_closedVertices.mpr ⟨by change (point a).1/3 ≤ m; omega,col⟩
  have back : (3*p.1,p.2) = point a := by
    refine Prod.ext ?_ rfl
    change 3*((point a).1/3) = (point a).1
    omega
  refine ⟨p,hp,?_⟩
  by_cases par : p.2%2 = 0
  · rcases marked.2 with down | up
    · exact ⟨true, by rw [← Cylinder.dart_point a]; simp [port,par,back,down]⟩
    · exact ⟨false, by rw [← Cylinder.dart_point a]; simp [port,par,back,up]⟩
  · rcases marked.2 with down | up
    · exact ⟨false, by rw [← Cylinder.dart_point a]; simp [port,par,back,down]⟩
    · exact ⟨true, by rw [← Cylinder.dart_point a]; simp [port,par,back,up]⟩

private theorem mapped_nodup (vs : List Vertex) (nd : vs.Nodup) (tag : Bool) :
    (vs.map (port tag)).Nodup :=
  List.pairwise_map.mpr (nd.imp (fun ne eq => ne (port_injective _ eq)))

private theorem interface_perm (n m : Nat) :
    (interfaceDarts n m).Perm
      ((closedVertices n m).map (port true) ++ (closedVertices n m).map (port false)) := by
  let vs := closedVertices n m
  have nd := closedVertices_nodup n m
  have allND : (vs.map (port true) ++ vs.map (port false)).Nodup := by
    refine List.nodup_append.mpr ⟨mapped_nodup _ nd _,mapped_nodup _ nd _,?_⟩
    intro x hx y hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    exact ports_disjoint _ _
  apply (List.perm_ext_iff_of_nodup ((Cylinder.rotation n (3*m)).nodup.filter _) allND).mpr
  intro a
  constructor
  · intro mem
    obtain ⟨p,hp,tag,rfl⟩ := port_exists mem
    cases tag
    · exact List.mem_append_right _ (List.mem_map_of_mem hp)
    · exact List.mem_append_left _ (List.mem_map_of_mem hp)
  · intro mem
    rcases List.mem_append.mp mem with l | r
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp l
      exact port_mem hp true
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp r
      exact port_mem hp false

private def predecessorEdges (rs : Rows n) : List Edge :=
  (closedVertices n rs.length).map fun a => (a,predecessor rs a)

private theorem predecessor_count (rs : Rows n) :
    graphComponentCount (closedVertices n rs.length) (predecessorEdges rs) = componentCount (routed rs) := by
  rw [componentCount_eq_successorGraph]
  let vs := closedVertices n rs.length
  have valid (a : Vertex) (ha : a ∈ vs) : InGrid n rs.length a := mem_closedVertices.mp ha
  have maps (e : Edge) (he : e ∈ predecessorEdges rs) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact ⟨hx,mem_closedVertices.mpr (predecessor_in_grid _ (valid x hx))⟩
  have maps' (e : Edge) (he : e ∈ successorEdges rs) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact ⟨hx,mem_closedVertices.mpr (successor_in_grid _ (valid x hx))⟩
  apply graphComponentCount_congr _ _ _ (closedVertices_nodup _ _) maps maps'
  intro x y
  constructor
  · apply Connected.map id _ _
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have inverse := successor_predecessor rs (valid a ha)
    have mem : (predecessor rs a,a) ∈ successorEdges rs :=
      List.mem_map.mpr ⟨predecessor rs a,(maps _ he).2,Prod.ext rfl inverse⟩
    exact (Connected.edge mem).symm
  · apply Connected.map id _ _
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    have inverse := predecessor_successor rs (valid a ha)
    have mem : (successor rs a,a) ∈ predecessorEdges rs :=
      List.mem_map.mpr ⟨successor rs a,(maps' _ he).2,Prod.ext rfl inverse⟩
    exact (Connected.edge mem).symm

/-- The ribbon boundary has one graph for each tag. The two graphs are
the checkerboard smoothing successor and the opposite smoothing predecessor. -/
theorem face_count_two_smoothings (rows : Rows n) {selected : List (Fin rows.length)} (nd : selected.Nodup) :
    (Cylinder.rotation n (3*rows.length)).faceCount (augmentedBands rows selected) =
      componentCount (routed (tagRows rows selected true)) + componentCount (routed (tagRows rows selected false)) := by
  rw [face_count_eq_return_count rows nd]
  let vs := closedVertices n rows.length
  let eT := successorEdges (tagRows rows selected true)
  let eF := predecessorEdges (tagRows rows selected false)
  let enc (tag : Bool) (e : Edge) : Edge := (port tag e.1,port tag e.2)
  have vsT : closedVertices n (tagRows rows selected true).length = vs := by simp [vs]
  have vsF : closedVertices n (tagRows rows selected false).length = vs := by simp [vs]
  have mapT : (vs.map (fun p => (port true p, returned rows selected (port true p)))) = eT.map (enc true) := by
    unfold eT successorEdges
    rw [vsT,List.map_map]
    apply List.map_congr_left
    intro a ha
    have eq := returned_port nd true (mem_closedVertices.mp ha)
    exact Prod.ext rfl (by simpa only [ite_true, Function.comp_def, enc] using eq)
  have mapF : (vs.map (fun p => (port false p, returned rows selected (port false p)))) = eF.map (enc false) := by
    unfold eF predecessorEdges
    rw [vsF,List.map_map]
    apply List.map_congr_left
    intro a ha
    have eq := returned_port nd false (mem_closedVertices.mp ha)
    exact Prod.ext rfl (by simpa only [Bool.false_eq_true,ite_false, Function.comp_def, enc] using eq)
  have perm := (interface_perm n rows.length).map (fun a => (a,returned rows selected a))
  simp only [List.map_append,List.map_map,Function.comp_def] at perm
  change (returnEdges rows selected).Perm
    ((vs.map (fun p => (port true p, returned rows selected (port true p)))) ++
      (vs.map (fun p => (port false p, returned rows selected (port false p))))) at perm
  rw [mapT,mapF] at perm
  have validT (e : Edge) (he : e ∈ eT) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    refine ⟨vsT ▸ ha,?_⟩
    rw [← vsT]
    exact mem_closedVertices.mpr (successor_in_grid _ (mem_closedVertices.mp ha))
  have validF (e : Edge) (he : e ∈ eF) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    refine ⟨vsF ▸ ha,?_⟩
    rw [← vsF]
    exact mem_closedVertices.mpr (predecessor_in_grid _ (mem_closedVertices.mp ha))
  have vmT (e : Edge) (he : e ∈ eT.map (enc true)) : e.1 ∈ vs.map (port true) ∧ e.2 ∈ vs.map (port true) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_map_of_mem (validT _ ha).1,List.mem_map_of_mem (validT _ ha).2⟩
  have vmF (e : Edge) (he : e ∈ eF.map (enc false)) : e.1 ∈ vs.map (port false) ∧ e.2 ∈ vs.map (port false) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_map_of_mem (validF _ ha).1,List.mem_map_of_mem (validF _ ha).2⟩
  have valid (e : Edge) (he : e ∈ eT.map (enc true) ++ eF.map (enc false)) :
      e.1 ∈ interfaceDarts n rows.length ∧ e.2 ∈ interfaceDarts n rows.length := by
    have vp := interface_perm n rows.length
    rcases List.mem_append.mp he with le | ri
    · exact ⟨vp.mem_iff.mpr (List.mem_append_left _ (vmT _ le).1),vp.mem_iff.mpr (List.mem_append_left _ (vmT _ le).2)⟩
    · exact ⟨vp.mem_iff.mpr (List.mem_append_right _ (vmF _ ri).1),vp.mem_iff.mpr (List.mem_append_right _ (vmF _ ri).2)⟩
  let iv := interfaceDarts n rows.length
  have ndIf : iv.Nodup := (Cylinder.rotation n (3*rows.length)).nodup.filter _
  rw [← graphComponentCount_perm iv ndIf valid perm.symm, graphComponentCount_vertex_perm ndIf valid (interface_perm _ _)]
  rw [graphComponentCount_disjoint _ _ _ _
    (mapped_nodup _ (closedVertices_nodup _ _) _) (mapped_nodup _ (closedVertices_nodup _ _) _) vmT vmF]
  · change graphComponentCount (vs.map (port true)) (eT.map (fun e => (port true e.1,port true e.2))) +
      graphComponentCount (vs.map (port false)) (eF.map (fun e => (port false e.1,port false e.2))) = _
    rw [graphComponentCount_encode vs _ _ unport (unport_port _) (closedVertices_nodup _ _) validT,
      graphComponentCount_encode vs _ _ unport (unport_port _) (closedVertices_nodup _ _) validF]
    change graphComponentCount vs eT + graphComponentCount vs eF = _
    rw [← vsT, ← componentCount_eq_successorGraph]
    rw [vsT, ← vsF, predecessor_count]
  · intro x hx hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,_,eq⟩ := List.mem_map.mp hy
    exact ports_disjoint p q eq.symm

end Jones.RibbonGraph.SaddleTile
