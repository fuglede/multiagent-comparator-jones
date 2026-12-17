import ArborescentTopology.TraversalWrithe

/-!
# The normalized traversal polynomial of every projected Conway knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

namespace Drawing

variable [Fintype α] [Fintype β]
variable {B : Drawing d α} {C : Drawing e β}
variable {D : Crossings (B.closed C) (d.count + e.count)}
    {u : Angle ≃ₜ B.closed C} {π : Equiv.Perm (Visit (d.count+e.count))}

theorem evaluation (R : Reading (B.strands C) D u) (k : 0 < d.count+e.count)
    (p : Next (D.index u) π) (w j) :
    Bracket.evaluate π (R.convert (B.weights C)) w j =
      Diagram.evaluate d e (fun x => if x = j then 1 else 0) w := by
  rw [Bracket.evaluate,← Equiv.sum_comp R.convert,← Equiv.sum_comp (B.combine C),
    Fintype.sum_prod_type,Diagram.evaluate]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [read_power,B.count C R k p,add_assoc]

theorem normalized (h : B.FollowsArrows) (l : C.FollowsArrows)
    (s : SingleCycle d e) (R : Reading (B.strands C) D u)
    (k : 0 < d.count+e.count) (p : Next (D.index u) π) (j) :
    Raw.Laurent.parity (Bracket.writhe (R.convert (B.weights C))) *
      Bracket.evaluate π (R.convert (B.weights C))
        (-3*Bracket.writhe (R.convert (B.weights C))) j =
      Raw.Laurent.coeff (Raw.Laurent.substitute (Diagram.polynomial d e)) j := by
  rw [evaluation R k p]
  exact oriented_coeff _ _ s (arrows h l R) j

theorem coefficients (h : B.FollowsArrows) (l : C.FollowsArrows)
    (s : SingleCycle d e) (R : Reading (B.strands C) D u)
    (k : 0 < d.count+e.count) (p : Next (D.index u) π) (j) :
    Bracket.polynomial π (R.convert (B.weights C)) j =
      Raw.Laurent.coeff (Diagram.polynomial d e) j :=
  (normalized h l s R k p _).trans (Raw.FamilyPoly.sub_coeff _ _)

theorem read (h : B.FollowsArrows) (l : C.FollowsArrows)
    (s : SingleCycle d e) (k : 0 < d.count+e.count)
    (D : Crossings (B.closed C) (d.count+e.count)) (u : Angle ≃ₜ B.closed C)
    (p : Next (D.index u) π) : ∃ c, ∀ j, Bracket.polynomial π c j =
      Raw.Laurent.coeff (Diagram.polynomial d e) j := by
  have t : Nat.card (α ⊕ β) = d.count+e.count := by rw [Nat.card_sum,B.size,C.size]
  obtain ⟨R⟩ := reading t (B.crosses_view C) D u
  exact ⟨_,coefficients h l s R k p⟩

end Drawing

theorem draw_reads (s : SingleCycle d e) (k : 0 < d.count+e.count) :
    ∃ K : Set RoundThree, Ambient (d.close e) K ∧ Projection K (d.count+e.count) ∧
      Reads K (d.count+e.count) (Diagram.polynomial d e) := by
  obtain ⟨α,t,B,h⟩ := weighted d
  obtain ⟨β,w,C,l⟩ := weighted e
  have a : IsCircle (B.closed C) := by
    obtain ⟨H,_,j⟩ := B.realize C
    rw [← j]
    exact (single_circle d e s).image _
  obtain ⟨D⟩ := (B.projection C).list
  obtain ⟨u⟩ := a
  obtain ⟨π,p⟩ := D.order u k
  obtain ⟨c,r⟩ := Drawing.read h l s k D u p
  exact ⟨_,B.realize C,B.projection C,D,u,π,c,true,p,r⟩

theorem presentation_reads {K : Set RoundThree} (P : Presentation K)
    (c : IsConnected K) (k : 0 < P.left.count+P.right.count) :
    ∃ L, Ambient K L ∧ Projection L (P.left.count+P.right.count) ∧
      Reads L (P.left.count+P.right.count) P.coefficients := by
  obtain ⟨L,h,t,r⟩ := draw_reads (P.single c) k
  exact ⟨L,P.realizes.trans h,t,r⟩

theorem family_reads {n p : ℕ} (a : 0 < n) (b : p ≤ n) :
    ∃ K, Ambient (Series.knot n p) K ∧ Projection K (11*(n+1)) ∧
      Reads K (11*(n+1)) (Series.poly n p) := by
  have k := Series.balls n p a b
  rw [← k]
  exact draw_reads (Series.cycle _ _) (by omega)

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
