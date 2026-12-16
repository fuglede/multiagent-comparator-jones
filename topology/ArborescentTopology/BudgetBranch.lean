import ArborescentTopology.Peel

/-!
# Shortening a marked branch while retaining all attached strands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr Built Uses Marks)
open Assembly Jones.Arborescent.Tree Redraw

variable {T A B : Set Ball} {x y : Expr} {g : M} {o : Option Slot}
variable {m n i : ℤ} {s t : V} {q : ℕ}

theorem Budget.edge {a b : Slot} {e : Edge a b}
    (h : Budget T A n q) (w : e.Words s t m) (k : V) :
    Budget T (action e.marking.linearPart k A) (n+m) q := by
  obtain ⟨d,r,rfl⟩ := w
  rw [← r.1]
  exact h.word _ _

theorem leaf {a : Slot} (p : Weighted T x A i q)
    (b : x.box) (j : a.x = Raw.orient x.vec) (w : LeafWords a n) (k : V) :
    Budget T (action (M.twist a.n) k A) (n+i) q :=
  ((p.rational b).action _ k (twist_det a.n)).draw
    (Redraw.leaf ((Placed.rational_iff b).mpr rfl) b j w k)

def Form (T : Set Ball) (x : Expr) (A : Set Ball) (g : M) (o : Option Slot)
    (n i : ℤ) (q : ℕ) :=
  match o with
  | none => x.box ∧ n = 0
  | some a => ∃ D k, Budget T D (n+i) q ∧ Relative A (action (g.mul (M.twist a.n)) k D)

theorem Form.pre (a : Form T x A g o n i q) (h : M) (k : V)
    (d : h.det = 1) (b : x.box → y.box) :
    Form T y (action h k A) (h.mul g) o n i q := by
  cases o with
  | none => exact ⟨b a.1, a.2⟩
  | some z =>
    obtain ⟨D,l,u,r⟩ := a
    have e := action_relative r h k d
    rw [action_comp, ← M.assoc] at e
    exact ⟨_,_,u,e⟩

theorem Form.attach {a : Slot} {r : V} {v : Link a o} (p : Form T x A g o n i q)
    (b : Weighted T x A i q) (e : a.x = Raw.orient x.vec)
    (u : Uses g r v) (w : v.Words s t m) (k : V) :
    Budget T (action (M.twist a.n) k A) (n+m+i) q := by
  cases v with
  | endBox =>
    rw [p.2, zero_add]
    exact leaf b p.1 e w k
  | @middle z edge =>
    obtain ⟨D,l,c,h⟩ := p
    have j := action_relative h (M.twist a.n) k (twist_det _)
    rw [action_comp, ← M.assoc, ← (show edge.g = g from u.1)] at j
    rw [show n+m+i=n+i+m by omega]
    exact (c.edge (e := edge) w _).move (b.collar.marking _ _ (twist_det _)) j

theorem branch {ρ : Marks} {z : Branch} {p : Assembly.Plan z o} (h : Built ρ x g p)
    (a : Weighted T x A i q) (w : p.Words s t n) : Form T x A g o n i q := by
  induction h generalizing A n i q with
  | leaf => exact ⟨trivial,w⟩
  | turn _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (ih b w).pre _ _ (by decide) (fun u => u)
  | down _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (ih b w).pre _ _ (by decide) (fun u => u)
  | back _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (ih b w).pre _ _ (by decide) (fun u => u)
  | @node ρ x y g h v b c o u f p q i j ex ey _ a1 _ a2 ih jh =>
    obtain ⟨k,B,C,l₁,l₂,_,_,l,r,rfl,rfl,rfl⟩ := a
    obtain ⟨m,n,y',z,wp,wi,wq,wj,rfl⟩ := w
    have left := (ih l wp).attach l ex a1 wi ⟨0,0⟩
    have right := (jh r wq).attach r ey a2 wj ⟨0,f.b.n⟩
    have d := left.sum right
    rw [show m+n+l₁+(y'+z+l₂) = m+n+y'+z+(l₁+l₂) by omega] at d
    have t := Redraw.balanced l.collar r.collar _ _ _ f.balance
    have e := action_relative t M.one k (by decide)
    rw [action_comp] at e
    exact ⟨_,_,d,e⟩

end Jones.Arborescent.Pillow.Geometry.Insertion
