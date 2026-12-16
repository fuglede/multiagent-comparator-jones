import ArborescentTopology.WordAction

/-!
# Realization of every open marked branch with its single remaining edge map
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Redraw

open Topology unitInterval Ball SumBall

open Raw (Expr Built Uses Marks)
open Assembly Jones.Arborescent.Tree

/-- At the root slot we leave its balanced twist in the outgoing
matrix. The tangle inside that map has the stated crossing count. -/
def BranchForm (x : Expr) (A : Set Ball) (g : M) (o : Option Slot) (n : ℤ) :=
  match o with
  | none => x.box ∧ n = 0
  | some a => ∃ D k, Draws D n ∧ Relative A (action (g.mul (M.twist a.n)) k D)

variable {x y : Expr} {A : Set Ball} {g : M} {o : Option Slot} {m n : ℤ} {s t : V}

theorem BranchForm.pre (a : BranchForm x A g o n) (h : M) (k : V)
    (d : h.det = 1) (b : x.box → y.box) :
    BranchForm y (action h k A) (h.mul g) o n := by
  cases o with
  | none => exact ⟨b a.1, a.2⟩
  | some z =>
    obtain ⟨D,l,u,r⟩ := a
    have e := action_relative r h k d
    rw [action_comp, ← M.assoc] at e
    exact ⟨_,_,u,e⟩

theorem BranchForm.attach {a : Slot} {r : V} {i : Link a o} (p : BranchForm x A g o n)
    (b : Placed join x A) (e : a.x = Raw.orient x.vec)
    (u : Uses g r i) (w : i.Words s t m) (k : V) :
    Draws (action (M.twist a.n) k A) (n+m) := by
  cases i with
  | endBox =>
    rw [p.2, zero_add]
    exact leaf b p.1 e w k
  | @middle z edge =>
    obtain ⟨D,l,c,h⟩ := p
    have j := action_relative h (M.twist a.n) k (twist_det _)
    rw [action_comp, ← M.assoc, ← (show edge.g = g from u.1)] at j
    exact (c.edge (e := edge) w _).move j

theorem branch_det {ρ : Marks} {z : Branch} {p : Plan z o} (h : Built ρ x g p) : g.det = 1 := by
  induction h with
  | leaf | node => rfl
  | turn _ i | down _ i | back _ i => rw [M.det_mul, i, mul_one]; rfl

theorem branch {ρ : Marks} {z : Branch} {p : Plan z o} (h : Built ρ x g p)
    (a : Placed join x A) (w : p.Words s t n) : BranchForm x A g o n := by
  induction h generalizing A n with
  | leaf => exact ⟨trivial,w⟩
  | turn _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b w).pre _ _ (by decide) (fun u => u)
  | down _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b w).pre _ _ (by decide) (fun u => u)
  | back _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b w).pre _ _ (by decide) (fun u => u)
  | @node ρ x y g h v b c o u f p q i j ex ey _ a1 _ a2 ih jh =>
    obtain ⟨k,B,C,l,r,rfl⟩ := a
    obtain ⟨m,n,y',z,wp,wi,wq,wj,rfl⟩ := w
    have left := (ih l wp).attach l ex a1 wi ⟨0,0⟩
    have right := (jh r wq).attach r ey a2 wj ⟨0,f.b.n⟩
    have d := left.sum right
    rw [← add_assoc] at d
    have t := balanced (placed_collared l) (placed_collared r) _ _ _ f.balance
    have e := action_relative t M.one k (by decide)
    rw [action_comp] at e
    exact ⟨_,_,d,e⟩

end Jones.Arborescent.Pillow.Geometry.Redraw
