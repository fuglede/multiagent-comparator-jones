import Proofs.SmoothingOrientation
import Proofs.CutPermutation
import Proofs.FourTailFaces

namespace Jones.BraidFaceQuotient

open SmoothingOrientation ResolutionComponents ComponentGraph

/-- The two sources of each saddle lie in different columns.
Sources belonging to different rows cannot coincide. -/
theorem source_index_injective {r s c d : Nat} (h : source r c = source s d) :
    r = s ∧ c = d := by
  have hc : c = d := by simpa only [source_column] using congrArg Prod.snd h
  subst d
  have hr := congrArg Prod.fst h
  unfold source at hr
  by_cases hp : c % 2 = 0 <;> simp [hp] at hr <;> exact ⟨hr, rfl⟩

private theorem source_in_grid {n m r c : Nat} (hr : r < m) (hc : c ≤ n) :
    InGrid n m (source r c) := by
  unfold source
  split <;> constructor <;> dsimp <;> omega

/-- Transposition of two chosen source vertices. -/
def exchangeSources (a b x : Vertex) : Vertex :=
  if x = a then b else if x = b then a else x

theorem exchangeSources_involutive {a b : Vertex} (ne : a ≠ b) (x : Vertex) :
    exchangeSources a b (exchangeSources a b x) = x := by
  by_cases h : x = a
  · subst x
    simp [exchangeSources, ne.symm]
  · by_cases h' : x = b
    · subst x
      simp [exchangeSources, ne.symm]
    · simp [exchangeSources, h, h']

private theorem exchangeSources_in_grid {n m : Nat} {a b x : Vertex}
    (ha : InGrid n m a) (hb : InGrid n m b) (hx : InGrid n m x) :
    InGrid n m (exchangeSources a b x) := by
  unfold exchangeSources
  split
  · exact hb
  · split
    · exact ha
    · exact hx

private theorem apply_exchangeSources (f : Vertex → α) (a b x : Vertex) :
    f (exchangeSources a b x) =
      if x = a then f b else if x = b then f a else f x := by
  by_cases ha : x = a
  · simp only [exchangeSources, ite_eq_left ha]
  · by_cases hb : x = b
    · simp only [exchangeSources, ite_eq_right ha, ite_eq_left hb]
    · simp only [exchangeSources, ite_eq_right ha, ite_eq_right hb]

/-- Switching either way across a cube edge precomposes the successor by
the transposition of the two sources. -/
theorem successor_toggle (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (hr : rows[r]? = some (i,p)) (v : Vertex) (hv : InGrid n rows.length v) :
    successor (rows.set r (i,!p)) v =
      successor rows (exchangeSources (source r i.val) (source r (i.val + 1)) v) := by
  let a := source r i.val
  let b := source r (i.val + 1)
  have ne : a ≠ b := fun h => by have hc := (source_index_injective h).2; omega
  have hi := i.isLt
  have hlt : r < rows.length := (List.getElem?_eq_some_iff.mp hr).1
  cases p
  · have h := successor_switch rows hr v hv
    change successor (rows.set r (i,true)) v = successor rows (exchangeSources a b v)
    simpa only [apply_exchangeSources, a, b] using h
  · let changed := rows.set r (i,false)
    have hlen : changed.length = rows.length := List.length_set
    have hr' : changed[r]? = some (i,false) := List.getElem?_set_self hlt
    have restore : changed.set r (i,true) = rows := by
      have hh := (List.getElem?_eq_some_iff.mp hr).2
      unfold changed
      rw [List.set_set, ← hh, List.set_getElem_self hlt]
    have hOther : InGrid n changed.length (exchangeSources a b v) := by
      rw [hlen]
      exact exchangeSources_in_grid (source_in_grid hlt (by omega))
        (source_in_grid hlt (by omega)) hv
    have h := successor_switch changed hr' (exchangeSources a b v) hOther
    rw [restore] at h
    change successor rows (exchangeSources a b v) =
      _ at h
    have hNew : successor rows (exchangeSources a b v) =
        successor changed (exchangeSources a b (exchangeSources a b v)) := by
      rw [apply_exchangeSources (successor changed) a b (exchangeSources a b v)]
      exact h
    rw [exchangeSources_involutive ne] at hNew
    exact hNew.symm

/-- Data of a two-dimensional braid resolution cube face. -/
structure Face (n : Nat) where
  rows : List (SmoothRow n)
  firstRow : Nat
  secondRow : Nat
  firstIndex : Fin n
  secondIndex : Fin n
  firstBit : Bool
  secondBit : Bool
  rows_ne : firstRow ≠ secondRow
  first_spec : rows[firstRow]? = some (firstIndex, firstBit)
  second_spec : rows[secondRow]? = some (secondIndex, secondBit)

namespace Face

variable (face : Face n)

def a : Vertex := source face.firstRow face.firstIndex.val
def b : Vertex := source face.firstRow (face.firstIndex.val + 1)
def c : Vertex := source face.secondRow face.secondIndex.val
def d : Vertex := source face.secondRow (face.secondIndex.val + 1)

def firstSwap : Vertex → Vertex := exchangeSources face.a face.b
def secondSwap : Vertex → Vertex := exchangeSources face.c face.d

def firstCorner : List (SmoothRow n) :=
  face.rows.set face.firstRow (face.firstIndex,!face.firstBit)

def secondCorner : List (SmoothRow n) :=
  face.rows.set face.secondRow (face.secondIndex,!face.secondBit)

def finalCorner : List (SmoothRow n) :=
  face.firstCorner.set face.secondRow (face.secondIndex,!face.secondBit)

theorem finalCorner_other_order :
    face.finalCorner = face.secondCorner.set face.firstRow (face.firstIndex,!face.firstBit) :=
  List.set_comm _ _ face.rows_ne

theorem first_ne : face.a ≠ face.b := by
  intro h
  have hc := (source_index_injective h).2
  omega

theorem second_ne : face.c ≠ face.d := by
  intro h
  have hc := (source_index_injective h).2
  omega

theorem disjoint_sources :
    face.a ≠ face.c ∧ face.a ≠ face.d ∧ face.b ≠ face.c ∧ face.b ≠ face.d :=
  ⟨fun h => face.rows_ne (source_index_injective h).1,
   fun h => face.rows_ne (source_index_injective h).1,
   fun h => face.rows_ne (source_index_injective h).1,
   fun h => face.rows_ne (source_index_injective h).1⟩

theorem firstCorner_successor {v : Vertex} (hv : InGrid n face.rows.length v) :
    successor face.firstCorner v = successor face.rows (face.firstSwap v) :=
  successor_toggle face.rows face.first_spec v hv

theorem secondCorner_successor {v : Vertex} (hv : InGrid n face.rows.length v) :
    successor face.secondCorner v = successor face.rows (face.secondSwap v) :=
  successor_toggle face.rows face.second_spec v hv

private theorem grid_c : InGrid n face.rows.length face.c :=
  source_in_grid (List.getElem?_eq_some_iff.mp face.second_spec).1
    (by have hi := face.secondIndex.isLt; omega)

private theorem grid_d : InGrid n face.rows.length face.d :=
  source_in_grid (List.getElem?_eq_some_iff.mp face.second_spec).1
    (by have hi := face.secondIndex.isLt; omega)

/-- Orient the four corners using the same four cut tails. The final corner
reconnects the old heads by the two disjoint swaps. -/
theorem finalCorner_successor {v : Vertex} (hv : InGrid n face.rows.length v) :
    successor face.finalCorner v = successor face.rows (face.firstSwap (face.secondSwap v)) := by
  have hs : face.firstCorner[face.secondRow]? =
      some (face.secondIndex,face.secondBit) := by
    unfold firstCorner
    rw [List.getElem?_set_ne face.rows_ne]
    exact face.second_spec
  have hv' : InGrid n face.firstCorner.length v := by
    simpa only [firstCorner, List.length_set] using hv
  change successor (face.firstCorner.set face.secondRow (face.secondIndex,!face.secondBit)) v = _
  rw [successor_toggle face.firstCorner hs v hv']
  have hv'' : InGrid n face.rows.length (face.secondSwap v) :=
    exchangeSources_in_grid face.grid_c face.grid_d hv
  exact face.firstCorner_successor hv''

open Khovanov.FourTailFaces CutPermutation

def tailVertex (i : Port) : Vertex :=
  Quad.get (face.a,face.b,face.c,face.d) i

private theorem grid_a : InGrid n face.rows.length face.a :=
  source_in_grid (List.getElem?_eq_some_iff.mp face.first_spec).1
    (by have hi := face.firstIndex.isLt; omega)

private theorem grid_b : InGrid n face.rows.length face.b :=
  source_in_grid (List.getElem?_eq_some_iff.mp face.first_spec).1
    (by have hi := face.firstIndex.isLt; omega)

theorem tailVertex_in_grid (i : Port) : InGrid n face.rows.length (face.tailVertex i) := by
  rcases four_cases i with rfl | rfl | rfl | rfl
  · exact face.grid_a
  · exact face.grid_b
  · exact face.grid_c
  · exact face.grid_d

theorem tailVertex_injective (i j : Port) (h : face.tailVertex i = face.tailVertex j) : i = j := by
  obtain ⟨ac,ad,bc,bd⟩ := face.disjoint_sources
  have ab := face.first_ne
  have cd := face.second_ne
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    simp [tailVertex, Quad.get, ab, ac, ad, bc, bd, cd,
      ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm] at h ⊢

theorem firstSwap_at_port (i : Port) :
    face.firstSwap (face.tailVertex i) = face.tailVertex (flipPort .first i) := by
  obtain ⟨ac,ad,bc,bd⟩ := face.disjoint_sources
  have ab := face.first_ne
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    simp [firstSwap, exchangeSources, tailVertex, Quad.get, flipPort, Saddle.left, Saddle.right,
      ab.symm, ac.symm, ad.symm, bc.symm, bd.symm]

theorem secondSwap_at_port (i : Port) :
    face.secondSwap (face.tailVertex i) = face.tailVertex (flipPort .second i) := by
  obtain ⟨ac,ad,bc,bd⟩ := face.disjoint_sources
  have cd := face.second_ne
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    simp [secondSwap, exchangeSources, tailVertex, Quad.get, flipPort, Saddle.left, Saddle.right,
      cd.symm, ac, ad, bc, bd]

private theorem successor_map_perm :
    ((closedVertices n face.rows.length).map (successor face.rows)).Perm
      (closedVertices n face.rows.length) := by
  let vs := closedVertices n face.rows.length
  have hn := closedVertices_nodup n face.rows.length
  have hnMap : (vs.map (successor face.rows)).Nodup := by
    apply List.pairwise_map.mpr
    apply hn.imp_of_mem
    intro x y hx hy ne eq
    have hh := congrArg (predecessor face.rows) eq
    rw [predecessor_successor face.rows (mem_closedVertices.mp hx),
      predecessor_successor face.rows (mem_closedVertices.mp hy)] at hh
    exact ne hh
  apply (List.perm_ext_iff_of_nodup hnMap hn).mpr
  intro v
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact mem_closedVertices.mpr (successor_in_grid face.rows (mem_closedVertices.mp hx))
  · intro hm
    exact List.mem_map.mpr ⟨predecessor face.rows v,
      mem_closedVertices.mpr (predecessor_in_grid face.rows (mem_closedVertices.mp hm)),
      successor_predecessor face.rows (mem_closedVertices.mp hm)⟩

/-- Cut the four outgoing edges at the sources of the chosen saddle pair. -/
def cut : CutGraph where
  vertices := closedVertices n face.rows.length
  successor := successor face.rows
  tails := ports.map face.tailVertex
  vertices_nodup := closedVertices_nodup _ _
  tails_nodup := by
    have hn : ports.Nodup := by decide
    exact List.pairwise_map.mpr
      (hn.imp (fun ne eq => ne (face.tailVertex_injective _ _ eq)))
  tails_valid := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact mem_closedVertices.mpr (face.tailVertex_in_grid i)
  permutes := face.successor_map_perm

def ofPort (i : Port) : face.cut.Tail :=
  ⟨face.tailVertex i, List.mem_map.mpr ⟨i, mem_ports i, rfl⟩⟩

private theorem tail_in_ports (a : face.cut.Tail) :
    ∃ i : Port, face.tailVertex i = a.val := by
  obtain ⟨i, _, he⟩ := List.mem_map.mp a.property
  exact ⟨i, he⟩

noncomputable def toPort (t : face.cut.Tail) : Port := (face.tail_in_ports t).choose

theorem ofPort_toPort (t : face.cut.Tail) : face.ofPort (face.toPort t) = t :=
  Subtype.ext (face.tail_in_ports t).choose_spec

theorem toPort_ofPort (i : Port) : face.toPort (face.ofPort i) = i :=
  face.tailVertex_injective _ _ (face.tail_in_ports (face.ofPort i)).choose_spec

/-- The four-port permutation read off from the actual braid face. -/
noncomputable def permutation : Permutation :=
  Quad.ofFunction fun i => face.toPort (face.cut.nextTail (face.ofPort i))

theorem permutation_isPermutation : isPermutation face.permutation = true := by
  apply ofFunction_isPermutation
  intro a b eq
  have h := congrArg face.ofPort eq
  simp only [ofPort_toPort] at h
  have eqTail := face.cut.nextTail_bijective.1 _ _ h
  have e := congrArg face.toPort eqTail
  simpa only [toPort_ofPort] using e

inductive Corner where
  | start
  | first
  | second
  | finish

def rowsAt : Corner → List (SmoothRow n)
  | .start => face.rows
  | .first => face.firstCorner
  | .second => face.secondCorner
  | .finish => face.finalCorner

def portAt : Corner → Port → Port
  | .start => id
  | .first => flipPort .first
  | .second => flipPort .second
  | .finish => flipPort .first ∘ flipPort .second

noncomputable def permutationAt : Corner → Permutation
  | .start => face.permutation
  | .first => switch face.permutation .first
  | .second => switch face.permutation .second
  | .finish => switch (switch face.permutation .first) .second

theorem permutationAt_valid (corner : Corner) : isPermutation (face.permutationAt corner) = true := by
  have hp := face.permutation_isPermutation
  cases corner
  · exact hp
  · exact switch_isPermutation _ hp _
  · exact switch_isPermutation _ hp _
  · exact switch_isPermutation _ (switch_isPermutation _ hp _) _

theorem permutationAt_get (corner : Corner) (i : Port) :
    (face.permutationAt corner).get i = face.permutation.get (portAt corner i) := by
  cases corner <;> simp [permutationAt, portAt, get_switch, Function.comp_apply]

private theorem rowsAt_length (corner : Corner) : (face.rowsAt corner).length = face.rows.length := by
  cases corner <;> simp [rowsAt, firstCorner, secondCorner, finalCorner]

private theorem successor_portAt (corner : Corner) (i : Port) :
    successor (face.rowsAt corner) (face.tailVertex i) =
      successor face.rows (face.tailVertex (portAt corner i)) := by
  have hi := face.tailVertex_in_grid i
  cases corner
  · rfl
  · exact (face.firstCorner_successor hi).trans (congrArg _ (face.firstSwap_at_port i))
  · exact (face.secondCorner_successor hi).trans (congrArg _ (face.secondSwap_at_port i))
  · change successor face.finalCorner (face.tailVertex i) =
      successor face.rows (face.tailVertex (flipPort .first (flipPort .second i)))
    rw [face.finalCorner_successor hi, face.secondSwap_at_port, face.firstSwap_at_port]

private theorem successor_outside (corner : Corner) {v : Vertex}
    (hv : v ∈ face.cut.kept) :
    successor (face.rowsAt corner) v = successor face.rows v := by
  obtain ⟨hv, ht⟩ := face.cut.mem_kept.mp hv
  have hg := mem_closedVertices.mp hv
  have aNe : v ≠ face.a := fun he => ht (he.symm ▸ (face.ofPort 0).property)
  have bNe : v ≠ face.b := fun he => ht (he.symm ▸ (face.ofPort 1).property)
  have cNe : v ≠ face.c := fun he => ht (he.symm ▸ (face.ofPort 2).property)
  have dNe : v ≠ face.d := fun he => ht (he.symm ▸ (face.ofPort 3).property)
  have hFirst : face.firstSwap v = v := by
    simp [firstSwap, exchangeSources, aNe, bNe]
  have hSecond : face.secondSwap v = v := by
    simp [secondSwap, exchangeSources, cNe, dNe]
  cases corner
  · rfl
  · change successor face.firstCorner v = _
    rw [face.firstCorner_successor hg, hFirst]
  · change successor face.secondCorner v = _
    rw [face.secondCorner_successor hg, hSecond]
  · change successor face.finalCorner v = _
    rw [face.finalCorner_successor hg, hSecond, hFirst]

noncomputable def reconnection (corner : Corner) (a : face.cut.Tail) : face.cut.Tail :=
  face.ofPort (portAt corner (face.toPort a))

theorem reconnection_ofPort (corner : Corner) (i : Port) :
    face.reconnection corner (face.ofPort i) = face.ofPort (portAt corner i) := by
  simp only [reconnection, toPort_ofPort]

theorem completed_perm (corner : Corner) :
    (face.cut.completedEdges (face.reconnection corner)).Perm (successorEdges (face.rowsAt corner)) := by
  unfold successorEdges
  rw [face.rowsAt_length]
  apply face.cut.completedEdges_perm
  · intro a
    have h := face.successor_portAt corner (face.toPort a)
    change successor (face.rowsAt corner) (face.ofPort (face.toPort a)).val =
        face.cut.successor (face.reconnection corner a).val at h
    simpa only [ofPort_toPort] using h
  · exact fun _ => face.successor_outside corner

private theorem nextTail_ofPort (i : Port) :
    face.cut.nextTail (face.ofPort i) = face.ofPort (face.permutation.get i) := by
  unfold permutation
  rw [Quad.get_ofFunction, ofPort_toPort]

private theorem quotient_eq (corner : Corner) :
    face.cut.quotientEdges (face.reconnection corner) =
      ports.map (fun i => (face.tailVertex i, face.tailVertex ((face.permutationAt corner).get i))) := by
  unfold CutPermutation.CutGraph.quotientEdges
  change (ports.map face.tailVertex).attach.map
    (fun a : face.cut.Tail => (a.val, (face.cut.nextTail (face.reconnection corner a)).val)) = _
  rw [List.attach_map]
  change (ports.attach.map (fun i => face.ofPort i.val)).map
    (fun a => (a.val, (face.cut.nextTail (face.reconnection corner a)).val)) = _
  rw [List.map_map]
  calc
    _ = ports.attach.map
        (fun i => (face.tailVertex i.val, face.tailVertex ((face.permutationAt corner).get i.val))) := by
      apply List.map_congr_left
      intro i _
      change (face.tailVertex i.val,
        (face.cut.nextTail (face.reconnection corner (face.ofPort i.val))).val) = _
      rw [face.reconnection_ofPort, face.nextTail_ofPort, face.permutationAt_get]
      rfl
    _ = _ := List.attach_map_val (l := ports)
      (f := fun i => (face.tailVertex i, face.tailVertex ((face.permutationAt corner).get i)))

private theorem transport {es fs : List Edge} (map : Vertex → Vertex)
    (step : ∀ {x y}, (x,y) ∈ es → Connected fs (map x) (map y))
    {x y : Vertex} (h : Connected es x y) : Connected fs (map x) (map y) := by
  induction h with
  | refl _ => exact .refl _
  | edge h => exact step h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem connected_perm {es fs : List Edge} (p : es.Perm fs) (x y : Vertex) :
    Connected es x y ↔ Connected fs x y :=
  ⟨transport id (fun hm => .edge (p.mem_iff.mp hm)),
    transport id (fun hm => .edge (p.mem_iff.mpr hm))⟩

private def standardPort (v : Vertex) : Port := ⟨v.2 % 4, Nat.mod_lt _ (by decide)⟩

private theorem standardPort_vertex (i : Port) : standardPort (portVertex i) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

private noncomputable def actualPort (v : Vertex) : Port := by
  classical
  exact if h : v ∈ face.cut.tails then face.toPort ⟨v,h⟩ else 0

private theorem actualPort_tailVertex (i : Port) : face.actualPort (face.tailVertex i) = i := by
  unfold actualPort
  have hm : face.tailVertex i ∈ face.cut.tails := (face.ofPort i).property
  rw [dite_eq_left hm]
  exact face.toPort_ofPort i

private theorem connected_quotient_iff_portEdges (corner : Corner) (i j : Port) :
    Connected (face.cut.quotientEdges (face.reconnection corner)) (face.tailVertex i) (face.tailVertex j)
      ↔ Connected (portEdges (face.permutationAt corner)) (portVertex i) (portVertex j) := by
  rw [face.quotient_eq]
  constructor
  · intro h
    suffices h' : Connected (portEdges (face.permutationAt corner))
        (portVertex (face.actualPort (face.tailVertex i)))
        (portVertex (face.actualPort (face.tailVertex j))) by
      simpa only [actualPort_tailVertex] using h'
    apply transport (portVertex ∘ face.actualPort) _ h
    intro x y he
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp he
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [Function.comp_apply, actualPort_tailVertex]
    exact .edge (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h
    suffices h' : Connected
        (ports.map fun a => (face.tailVertex a, face.tailVertex ((face.permutationAt corner).get a)))
        (face.tailVertex (standardPort (portVertex i)))
        (face.tailVertex (standardPort (portVertex j))) by
      simpa only [standardPort_vertex] using h'
    apply transport (face.tailVertex ∘ standardPort) _ h
    intro x y he
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp he
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [Function.comp_apply, standardPort_vertex]
    exact .edge (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem connected_at_iff_completed (corner : Corner) (x y : Vertex) :
    Connected (closedEdges ((face.rowsAt corner).map toRouting)) x y
      ↔ Connected (face.cut.completedEdges (face.reconnection corner)) x y :=
  (connected_iff_successorEdges _ _ _).trans (connected_perm (face.completed_perm corner).symm _ _)

/-- The four-port permutation computes exactly the connectivity among
the four cut tails in each actual braid resolution at this cube face. -/
theorem connected_corner_iff_sameCycle (corner : Corner) (i j : Port) :
    Connected (closedEdges ((face.rowsAt corner).map toRouting)) (face.tailVertex i) (face.tailVertex j)
      ↔ sameCycle (face.permutationAt corner) i j = true := by
  refine (connected_iff_successorEdges _ _ _).trans ?_
  refine (connected_perm (face.completed_perm corner).symm _ _).trans ?_
  refine (face.cut.connected_iff_quotient (face.reconnection corner) (face.ofPort i) (face.ofPort j)).trans ?_
  exact (face.connected_quotient_iff_portEdges corner i j).trans
    (sameCycle_iff_connected _ (face.permutationAt_valid corner) i j).symm

end Face

end Jones.BraidFaceQuotient
