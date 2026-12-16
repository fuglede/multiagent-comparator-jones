import ArborescentTopology.BranchDraw

/-!
# Closing the two shortened branches in the original three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Redraw

open Topology unitInterval Ball SumBall

open Raw (Expr Built Marks)
open Assembly Jones.Arborescent.Tree Three

def ClosedDraw (S : Set Model) (n : ℤ) :=
  ∃ d e : Diagram, Ambient S (numerator d.realize e.realize) ∧ (d.count:ℤ)+e.count = n

variable {A B C : Set Ball} {m n : ℤ} {s t : V} {x y z : Expr}

theorem ClosedDraw.pre {S T} (h : ClosedDraw T n) (r : Ambient S T) : ClosedDraw S n := by
  obtain ⟨d,e,k,u⟩ := h
  exact ⟨d,e,r.trans k,u⟩

theorem Draws.close (a : Draws A m) (b : Draws B n) :
    ClosedDraw (numerator A B) (m+n) := by
  obtain ⟨d,h,rfl⟩ := a.diagram
  obtain ⟨e,k,rfl⟩ := b.diagram
  exact ⟨d,e,numerator_relative h k,rfl⟩

theorem base (a : Placed join x A) (b : Placed join y B)
    (u : x.box) (v : y.box) (e : V.UnitVal (x.vec.pair y.vec)) :
    ClosedDraw (numerator A B) 0 := by
  refine ⟨.horizontal, .vertical, ?_, rfl⟩
  rw [a.rational_eq u, b.rational_eq v, numerator, reflected_slope]
  have k : numerator Diagram.horizontal.realize Diagram.vertical.realize = reference := by
    change numerator (Resolution.basic false) (Resolution.basic true) = _
    rw [numerator, Resolution.mirror_basic]
    rfl
  rw [k]
  exact unit_link e

theorem triple {v : Vertex} {f : Frame v} {i j k : ℤ}
    (a : Placed join x A) (b : Placed join y B) (c : Placed join z C)
    (u : x.box) (w : y.box) (r : z.box)
    (e : f.a.x = Raw.orient z.vec) (g : f.b.x = Raw.orient x.vec) (h : f.c.x = Raw.orient y.vec)
    (p : LeafWords f.a i) (q : LeafWords f.b j) (l : LeafWords f.c k) :
    ClosedDraw (numerator (join A B) C) (i+j+k) := by
  have t := balanced_closure (placed_collared a) (placed_collared b) C _ _ _ f.balance
  rw [show i+j+k = j+k+i by omega]
  exact (((leaf a u g q _).sum (leaf b w h l _)).close (leaf c r e p _)).pre t

theorem edge_matrix {a b : Slot} {e : Edge a b} {g h : M} (q : e.g = g.adj.mul h) :
    (g.mul (M.twist a.n)).adj.mul (h.mul (M.twist b.n)) = e.marking.linearPart := by
  rw [Raw.reverse_mul]
  change ((M.twist a.n).mul g.adj).mul (h.mul (M.twist b.n)) =
    ((M.twist a.n).mul e.g).mul (M.twist b.n)
  rw [q, M.assoc, M.assoc, M.assoc]

theorem edge {ρ τ : Marks} {g h : M} {b c : Branch} {i j : Slot}
    {p : Plan b (some i)} {q : Plan c (some j)} {e : Edge i j} {k l r : ℤ}
    (a : Placed join x A) (d : Placed join y B)
    (u : Built ρ x g p) (v : Built τ y h q) (m : e.g = g.adj.mul h)
    (l1 : p.Words s t k) (l2 : e.Words s t l) (l3 : q.Words s t r) :
    ClosedDraw (numerator A B) (k+l+r) := by
  obtain ⟨D,s',x',a'⟩ := branch u a l1
  obtain ⟨E,t',y',b'⟩ := branch v d l3
  apply ClosedDraw.pre _ (numerator_relative a' b')
  let F : M.Marking := ⟨g.mul (M.twist i.n),s'⟩
  have j' : F.linearPart.det = 1 := by
    rw [show F.linearPart = _ from rfl, M.det_mul, branch_det u, twist_det, mul_one]
  apply ClosedDraw.pre _ (transfer D (action (h.mul (M.twist j.n)) t' E) F j')
  change ClosedDraw (numerator D (action (opposite F).linearPart (opposite F).offset
    (action (h.mul (M.twist j.n)) t' E))) _
  rw [action_comp, opposite_part, show F.linearPart = g.mul (M.twist i.n) from rfl, edge_matrix m,
    show k+l+r=k+(r+l) by omega]
  exact x'.close (y'.edge l2 _)

end Jones.Arborescent.Pillow.Geometry.Redraw
