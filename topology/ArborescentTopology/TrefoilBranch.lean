import ArborescentTopology.TrefoilChart

/-!
# Reduction of a marked level-one branch to a standard trefoil exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Ball Examples Assembly Jones.Arborescent.Tree

variable {ρ : Marks} {x : Expr} {g : M} {z : Branch} {o : Option Slot}
    {p : Plan z o} {A : Set Ball}

theorem built_leaf (h : Built ρ x g p) (e : z = .leaf) : x.box := by
  induction h with
  | leaf => trivial
  | turn _ i | down _ i | back _ i => exact i e
  | node => contradiction

def HandForm (A : Set Ball) (g : M) (o : Option Slot) :=
  match o with
  | none => False
  | some s => ∃ b N k, HandMark s N ∧
      Relative A (Geometry.action (g.mul N) k (place (hand b)))

theorem HandForm.pre (a : HandForm A g o) (h : M) (k : V) (d : h.det = 1) :
    HandForm (Geometry.action h k A) (h.mul g) o := by
  cases o with
  | none => exact False.elim a
  | some s =>
    obtain ⟨b,N,l,t,r⟩ := a
    have e := action_relative r h k d
    rw [action_comp,← M.assoc] at e
    exact ⟨b,N,_,t,e⟩

theorem trefoil_branch (h : Built ρ x g p) (a : Placed join x A)
    (t : Connector.trefoil z) : HandForm A g o := by
  induction h generalizing A with
  | leaf => exact False.elim t
  | turn _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b t).pre _ _ (by decide)
  | down _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b t).pre _ _ (by decide)
  | back _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b t).pre _ _ (by decide)
  | @node ρ x y g h v b c o u f p q i j ex ey a1 _ a2 _ _ _ =>
    obtain ⟨k,B,C,l,r,rfl⟩ := a
    rw [Connector.trefoil,f.denoms.1,f.denoms.2.1,f.denoms.2.2] at t
    obtain ⟨x',y',d,w⟩ := t
    have m := placed_collared l
    have n := placed_collared r
    rw [Extremal.rational l (built_leaf a1 x') ex] at m ⊢
    rw [Extremal.rational r (built_leaf a2 y') ey] at n ⊢
    obtain ⟨b,k',t,j⟩ := hand_boxes d w f.wa m n
    have s := action_relative j M.one k (by decide)
    rw [action_comp] at s
    exact ⟨b,_,_,t,s⟩

end Jones.Arborescent.Pillow.Geometry.Direct
