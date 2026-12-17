import ArborescentTopology.TrefoilBranch

/-!
# The splice matrix at an edge of level one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Ball Examples Assembly Jones.Arborescent.Tree

def returnTurn : M := ⟨0,-1,1,0⟩

theorem exchange_matrix {g : M} (h : g.det = 1)
    (a : V.Projective (g.act ⟨1,0⟩) ⟨0,1⟩)
    (b : V.Projective (g.adj.act ⟨1,0⟩) ⟨0,1⟩) : g = M.turn ∨ g = returnTurn := by
  cases g
  simp [V.Projective,M.act,M.adj,V.sign] at a b
  simp only [M.det] at h
  simp only [M.turn,returnTurn,M.mk.injEq]
  grind

theorem hand_exchange {s t : Slot} {N R : M} (a : HandMark s N) (b : HandMark t R)
    (e : Edge s t) :
    N.adj.mul (e.g.mul R) = M.turn ∨ N.adj.mul (e.g.mul R) = returnTurn := by
  have d : N.adj.det = N.det := by simp [M.det,M.adj,mul_comm]
  apply exchange_matrix
  · rw [M.det_mul,M.det_mul,d,a.det,b.det,e.det]
    decide
  · rw [Raw.action,Raw.action,b.longitude]
    exact Raw.chain (Raw.carries _ e.toA) a.meridian
  rw [reverse_mul,reverse_mul,show N.adj.adj = N from rfl,Raw.action,Raw.action,a.longitude]
  exact Raw.chain (Raw.carries _ e.toB) b.meridian

theorem signed_turn (k : V) (A : Set Ball) :
    Geometry.action M.turn k A = Geometry.action returnTurn k A := by
  have e : onSphere (R := ℝ) ⟨M.turn,k⟩ = onSphere ⟨returnTurn,k⟩ := by
    funext t
    induction t using Quot.inductionOn with
    | _ z =>
      change proj (affine ⟨M.turn,k⟩ z) = proj (affine ⟨returnTurn,k⟩ z)
      refine proj_eq.mpr ⟨k,Or.inr ?_⟩
      simp only [affine,linear,shift,period,neg,M.turn,returnTurn,Prod.mk.injEq]
      push_cast
      constructor <;> ring
  unfold Geometry.action
  rw [e]

variable {ρ : Marks} {x y : Expr} {g h : M} {u v : Branch} {s t : Slot}
    {p : Plan u (some s)} {q : Plan v (some t)} {e : Edge s t} {A B : Set Ball}

theorem hand_edge (i : Built (Raw.side ρ false) x g p) (j : Built (Raw.side ρ true) y h q)
    (d : e.g = g.adj.mul h) (a : Placed join x A) (b : Placed join y B)
    (l : Connector.trefoil u) (r : Connector.trefoil v) :
    ∃ b c k, Ambient (numerator A B)
      (numerator (place (hand b)) (Geometry.action returnTurn k (place (hand c)))) := by
  obtain ⟨b₁,N,k,m,w⟩ := trefoil_branch i a l
  obtain ⟨c,R,o,n,z⟩ := trefoil_branch j b r
  let f : M.Marking := ⟨g.mul N,k⟩
  have dt : f.linearPart.det = 1 := by
    change (g.mul N).det = 1
    rw [M.det_mul,Redraw.branch_det i,m.det,one_mul]
  have F := (numerator_relative w z).trans (transfer _ _ f dt)
  change Ambient _ (numerator _ (Geometry.action (opposite f).linearPart (opposite f).offset
    (Geometry.action (h.mul R) o (place (hand c))))) at F
  have fe : f.linearPart = g.mul N := rfl
  rw [opposite_part,fe,action_comp,reverse_mul,M.assoc,← M.assoc g.adj h R,← d] at F
  rcases hand_exchange m n e with j|j
  · rw [j,signed_turn] at F
    exact ⟨b₁,c,_,F⟩
  rw [j] at F
  exact ⟨b₁,c,_,F⟩

end Jones.Arborescent.Pillow.Geometry.Direct
