import ArborescentTopology.BudgetBranch

/-!
# The three terminal closures with an arbitrary distinguished input
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr Built Marks)
open Assembly Jones.Arborescent.Tree Three Redraw

variable {T A B C : Set Ball} {m n o : ℤ} {s t : V} {x y z : Expr} {α β γ : ℕ}

theorem unit_axes {a b : V} (h : V.UnitVal (a.pair b)) :
    ∃ g : M, g.det = 1 ∧ g.inv.act a = ⟨1,0⟩ ∧ V.Projective (g.adj.act b) ⟨0,1⟩ := by
  let g : M := ⟨a.q, -b.q * a.pair b, a.p, b.p * a.pair b⟩
  have e : a.pair b * a.pair b = 1 := by rcases h with t | t <;> rw [t] <;> decide
  refine ⟨g, ?_, ?_, ?_⟩
  · simp only [g, M.det, V.pair] at e ⊢
    grind
  · simp only [g, M.inv, M.act, V.pair, V.mk.injEq] at e ⊢
    constructor <;> grind
  · have u : g.adj.act b = ⟨0,a.pair b⟩ := by
      simp only [g, M.adj, M.act, V.pair, V.mk.injEq]
      constructor <;> ring
    rw [u]
    rcases h with p | p
    · exact Or.inl (by rw [p])
    · exact Or.inr (by rw [p]; rfl)

theorem base (a : Weighted T x A m α) (b : Weighted T y B n β)
    (u : x.box) (v : y.box) (e : V.UnitVal (x.vec.pair y.vec)) :
    Done T (numerator A B) (m+n) (α+β) := by
  obtain ⟨g,d,f,j⟩ := unit_axes e
  let k : V := ⟨0,0⟩
  let z : M.Marking := ⟨g,k⟩
  let r := undoMark z
  have a' : r.linearPart.det = 1 := undo_det (g := z) d
  have l := (a.rational u).action r.linearPart r.offset a'
  rw [action_slope _ _ _ a', show r.linearPart = g.inv from rfl, f] at l
  have b' : (opposite z).linearPart.det = 1 := by
    rw [opposite_part]
    change g.d*g.a-g.b*g.c = 1
    unfold M.det at d
    rwa [mul_comm g.d g.a]
  have h := (b.rational v).action _ (opposite z).offset b'
  rw [action_slope _ _ _ b', opposite_part, show z.linearPart = g from rfl, slope_sign j] at h
  have c := h.draw (m := 0) ⟨Raw.infBox,_,Redraw.infinity,.refl _,rfl⟩
  rw [zero_add] at c
  have w := Load.basic l
  have t := transfer (action r.linearPart r.offset A) B z d
  change Ambient (numerator (action g k (action r.linearPart r.offset A)) B) _ at t
  rw [show action g k (action r.linearPart r.offset A) = A from forward_action _ _ d _] at t
  change Ambient _ (numerator _ (action (opposite z).linearPart (opposite z).offset B)) at t
  rw [opposite_part] at t
  exact (w.close c).pre t

theorem triple {v : Vertex} {f : Frame v} {i j k : ℤ}
    (a : Weighted T x A m α) (b : Weighted T y B n β) (c : Weighted T z C o γ)
    (u : x.box) (w : y.box) (r : z.box)
    (e : f.a.x = Raw.orient z.vec) (g : f.b.x = Raw.orient x.vec) (h : f.c.x = Raw.orient y.vec)
    (p : LeafWords f.a i) (q : LeafWords f.b j) (l : LeafWords f.c k) :
    Done T (numerator (join A B) C) (i+j+k+(m+n)+o) (α+β+γ) := by
  have t := balanced_closure a.collar b.collar C _ _ _ f.balance
  rw [show i+j+k+(m+n)+o = j+m+(k+n)+(i+o) by omega]
  exact (((leaf a u g q _).sum (leaf b w h l _)).close (leaf c r e p _)).pre t

theorem edge {ρ τ : Marks} {g h : M} {b c : Branch} {i j : Slot}
    {p : Assembly.Plan b (some i)} {q : Assembly.Plan c (some j)} {e : Edge i j} {k l r : ℤ}
    (a : Weighted T x A m α) (d : Weighted T y B n β)
    (u : Built ρ x g p) (v : Built τ y h q) (e₀ : e.g = g.adj.mul h)
    (l1 : p.Words s t k) (l2 : e.Words s t l) (l3 : q.Words s t r) :
    Done T (numerator A B) (k+l+r+m+n) (α+β) := by
  obtain ⟨D,s',x',a'⟩ := branch u a l1
  obtain ⟨E,t',y',b'⟩ := branch v d l3
  apply Done.pre _ (numerator_relative a' b')
  let F : M.Marking := ⟨g.mul (M.twist i.n),s'⟩
  have j' : F.linearPart.det = 1 := by
    rw [show F.linearPart = _ from rfl, M.det_mul, branch_det u, twist_det, mul_one]
  apply Done.pre _ (transfer D (action (h.mul (M.twist j.n)) t' E) F j')
  change Done T (numerator D (action (opposite F).linearPart (opposite F).offset
    (action (h.mul (M.twist j.n)) t' E))) _ _
  rw [action_comp, opposite_part, show F.linearPart = g.mul (M.twist i.n) from rfl,
    edge_matrix e₀, show k+l+r+m+n=k+m+(r+n+l) by omega]
  exact x'.close (y'.edge l2 _)

end Jones.Arborescent.Pillow.Geometry.Insertion
