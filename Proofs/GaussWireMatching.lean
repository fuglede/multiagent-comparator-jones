import Proofs.GaussPortBracket
import Proofs.BracketWireMatching

/-! The wires of a Gauss port diagram are a matching, with one wire for
each consecutive pair of visits. Contract each into its outgoing port. -/

namespace Jones.GaussReidemeister

open PortBracket

/-- Crossing label and over/under visit encoded together. -/
def Event.visitKey (e : Event) : Nat := 2*e.crossing + if e.over then 0 else 1

private theorem wire_pairs (a b : List Event) :
    (a.zip b).map (fun (e,f) => (e.leave,f.enter)) = (a.map Event.leave).zip (b.map Event.enter) := by
  induction a generalizing b with
  | nil => rfl
  | cons h t ih => cases b <;> simp [ih]

private theorem visit_ports_perm (g : Code) :
    (g.map Event.leave ++ g.map Event.enter).Perm (g.flatMap fun e => [e.enter,e.leave]) := by
  induction g with
  | nil => rfl
  | cons e tail ih =>
    simp only [List.map_cons, List.cons_append, List.flatMap_cons, List.nil_append]
    have mid : (tail.map Event.leave ++ e.enter :: tail.map Event.enter).Perm
        (e.enter :: (tail.map Event.leave ++ tail.map Event.enter)) := List.perm_middle
    exact (mid.cons e.leave).trans ((List.Perm.swap _ _ _).trans ((ih.cons e.leave).cons e.enter))

theorem portDiagram_wireEndpoints (g : Code) :
    (wireEndpoints (portDiagram g).wires).Perm (portDiagram g).vertices := by
  have turn : (g.drop 1 ++ g.take 1).Perm g := List.perm_append_comm.trans (by rw [List.take_append_drop])
  have len : (g.map Event.leave).length = ((g.drop 1 ++ g.take 1).map Event.enter).length := by
    simpa using turn.length_eq.symm
  simp only [portDiagram, wire_pairs]
  exact (wireEndpoints_zip_perm _ _ len).trans
    (((turn.map Event.enter).append_left _).trans (visit_ports_perm g))

private def portKey (v : Vertex) : Nat := 4*v.1+v.2

private theorem vertexKeys_eq (g : Code) : (portDiagram g).vertices.map portKey =
    (g.map Event.visitKey).flatMap (fun n => [2*n,2*n+1]) := by
  induction g with
  | nil => rfl
  | cons e t ih =>
    simp only [portDiagram] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, ih]
    cases h : e.over <;> simp [portKey, Event.enter, Event.leave, Event.visitKey, h] <;> omega

private theorem pairKeys_nodup (xs : List Nat) (nd : xs.Nodup) :
    (xs.flatMap (fun n => [2*n,2*n+1])).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp,ih nd.2,?_⟩
    intro x hx y hy same
    obtain ⟨n,hn,hy⟩ := List.mem_flatMap.mp hy
    have ne : a ≠ n := fun h => nd.1 (h ▸ hn)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

private theorem enter_mem (g : Code) {e : Event} (he : e ∈ g) : e.enter ∈ (portDiagram g).vertices :=
  List.mem_flatMap.mpr ⟨e,he,by simp⟩

private theorem leave_mem (g : Code) {e : Event} (he : e ∈ g) : e.leave ∈ (portDiagram g).vertices :=
  List.mem_flatMap.mpr ⟨e,he,by simp⟩

theorem portDiagram_valid (g : Code) (distinct : (g.map Event.visitKey).Nodup)
    (hasUnder : ∀ e ∈ g, e.over = true → 2*e.crossing+1 ∈ g.map Event.visitKey) : (portDiagram g).Valid := by
  have nums := pairKeys_nodup _ distinct
  rw [← vertexKeys_eq] at nums
  have nd := List.Pairwise.of_map portKey (fun _ _ h eq => h (congrArg portKey eq)) nums
  refine ⟨nd,?_,?_⟩
  · rw [validEdges_iff]
    intro e he
    have cover := portDiagram_wireEndpoints g
    exact ⟨cover.mem_iff.mp (List.mem_flatMap.mpr ⟨e,he,by simp⟩),
      cover.mem_iff.mp (List.mem_flatMap.mpr ⟨e,he,by simp⟩)⟩
  · intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    obtain ⟨inCode,isOver⟩ := List.mem_filter.mp he
    obtain ⟨f,hf,id⟩ := List.mem_map.mp (hasUnder e inCode isOver)
    have other : f.crossing = e.crossing ∧ f.over = false := by
      cases v : f.over <;> simp [Event.visitKey,v] at id <;> simp <;> omega
    have underIn : ({e with over := false} : Event).enter ∈ (portDiagram g).vertices := by
      simpa only [Event.enter,other.1,other.2] using enter_mem g hf
    have underOut : ({e with over := false} : Event).leave ∈ (portDiagram g).vertices := by
      simpa only [Event.leave,other.1,other.2] using leave_mem g hf
    intro x hx
    cases h : e.positive <;> simp [overCrossing, h, Crossing.ports] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl <;>
      first | exact enter_mem g inCode | exact leave_mem g inCode | exact underIn | exact underOut

theorem portDiagram_valid_of_keyPerm (g : Code) (n : Nat)
    (keys : (g.map Event.visitKey).Perm (List.range (2*n))) : (portDiagram g).Valid := by
  apply portDiagram_valid g (keys.nodup_iff.mpr List.nodup_range)
  intro e he over
  have lt := List.mem_range.mp (keys.mem_iff.mp (List.mem_map_of_mem (f := Event.visitKey) he))
  simp only [Event.visitKey, over, ↓reduceIte, Nat.add_zero] at lt
  exact keys.mem_iff.mpr (List.mem_range.mpr (by omega))

private theorem below_keys (g : Code) (k : Nat) :
    (below g k).map Event.visitKey = (g.map Event.visitKey).filter (· < 2*k) := by
  rw [List.filter_map]
  unfold below
  congr 2
  funext e
  apply Bool.eq_iff_iff.mpr
  cases h : e.over <;> simp [Event.visitKey, h] <;> omega

private theorem range_filter_lt (k n : Nat) (bound : k ≤ n) :
    (List.range n).filter (· < k) = List.range k := by
  have decomp : n = k + (n-k) := by omega
  rw [decomp, List.range_add, List.filter_append]
  have kept : (List.range k).filter (· < k) = List.range k :=
    List.filter_eq_self.mpr fun _ h => decide_eq_true (List.mem_range.mp h)
  have suffix : ((List.range (n-k)).map (k + ·)).filter (· < k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    simp
  rw [kept, suffix, List.append_nil]

theorem below_visitKeys_perm (g : Code) (n k : Nat) (bound : k ≤ n)
    (keys : (g.map Event.visitKey).Perm (List.range (2*n))) :
    ((below g k).map Event.visitKey).Perm (List.range (2*k)) := by
  rw [below_keys, ← range_filter_lt (2*k) (2*n) (by omega)]
  exact keys.filter (· < 2*k)

/-- The Gauss port-graph bracket with each fixed wire compressed to its
outgoing port. -/
theorem portDiagram_compressMatching_bracket (g : Code)
    (distinct : (g.map Event.visitKey).Nodup)
    (hasUnder : ∀ e ∈ g, e.over = true → 2*e.crossing+1 ∈ g.map Event.visitKey) :
    (portDiagram g).bracket = (portDiagram g).compressMatching.bracket :=
  (portDiagram g).compressMatching_bracket (portDiagram_valid g distinct hasUnder) (portDiagram_wireEndpoints g)

end Jones.GaussReidemeister
