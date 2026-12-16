import ArborescentTopology.ArcWiring

/-!
# The sum of two tangles as a pair of properly embedded arcs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt slice embed

theorem boundary_endpoints (d : Diagram) (p : Boundary) :
    pt 1 p ∈ d.realize ↔ p ∈ Set.range mark := by
  obtain ⟨A, a, H, _, f, e⟩ := d.placed
  rw [← e, ← marked_iff, ← Three.slope_boundary ⟨1,0⟩]
  change _ ↔ pt 1 p ∈ flat
  rw [← (placed_collared a).boundary]
  constructor
  · rintro ⟨x, b, u⟩
    exact (H.atTime 1).injective (u.trans (f 1 p).symm) ▸ b
  · exact fun b => ⟨_, b, f 1 p⟩

def seamPoint (b : Bool) := slice Patch.half (Patch.endpoint b)

theorem sum_intersection (d e : Diagram) :
    OnlyTwo (embed false '' d.realize) (embed true '' e.realize) (seamPoint false) (seamPoint true) := by
  rintro _ ⟨x, a, rfl⟩ ⟨y, _, h⟩
  obtain ⟨u, rfl, _⟩ := (embed_meet x y).mp h.symm
  obtain ⟨⟨i,b⟩, t⟩ := (boundary_endpoints _ _).mp a
  rw [← disk_mark] at t
  obtain ⟨rfl, _⟩ := disk_eq.mp t
  cases b
  · exact Or.inl (embed_inner false _)
  · exact Or.inr (embed_inner false _)

def leftPorts (z : Port) := if z.1 then seamPoint z.2 else corner z
def rightPorts (z : Port) := if z.1 then corner z else seamPoint z.2

theorem left_ports : embed false ∘ corner = leftPorts := by
  funext z
  rcases z with ⟨(_|_),b⟩
  · exact (ends false b).1
  · exact (ends false b).2

theorem right_ports : embed true ∘ corner = rightPorts := by
  funext z
  rcases z with ⟨(_|_),b⟩
  · exact (ends true b).2
  · exact (ends true b).1

theorem join_arcs {A B : Set Ball} {p q : Wiring} (l : WiredAt A p leftPorts)
    (r : WiredAt B q rightPorts) (m : OnlyTwo A B (seamPoint false) (seamPoint true))
    (h : p.join q ≠ .ring) : Wired (A ∪ B) (p.join q) := by
  have n : OnlyTwo A B (seamPoint true) (seamPoint false) := fun x a b => (m x a b).symm
  have t : OnlyTwo B A (seamPoint false) (seamPoint true) := fun x a b => m x b a
  cases p <;> cases q <;> try exact (h rfl).elim
  all_goals unfold WiredAt at l r
  · exact l.through r m
  · exact l.capped r m
  · exact l.through r m
  · rw [Set.union_comm]
    exact (r.reverse.capped l.swap t).swap
  · rw [Set.union_comm]
    exact (r.reverse.capped l.swap t).swap.last
  · exact l.through r.swap n
  · exact l.capped r.first n
  · exact l.through r.swap n

theorem wired (d : Diagram) (h : d.wires ≠ .ring) : Wired d.realize d.wires := by
  induction d with
  | horizontal => exact wired_flat
  | vertical => exact wired_vertical
  | tile b => exact wired_crossing b
  | turn d i =>
    exact (i (fun e => h (by rw [wires, e]; rfl))).turn
  | translate k d i => exact (i h).translate k
  | sum d e i j =>
    have t : d.wires.join e.wires ≠ .ring := h
    have a := i (fun z => t (by rw [z]; rfl))
    have b := j (fun z => t (by rw [z]; cases d.wires <;> rfl))
    have l := WiredAt.image a (embed_embedding false).continuous (embed_embedding false).injective
    have r := WiredAt.image b (embed_embedding true).continuous (embed_embedding true).injective
    rw [left_ports] at l
    rw [right_ports] at r
    exact join_arcs l r (sum_intersection _ _) t

end Jones.Arborescent.Pillow.Geometry.Diagram
