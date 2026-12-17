import ArborescentTopology.PortArrows

/-!
# The oriented crossing weight from the directions of the two strands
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

open LocalCrossing

variable {K L M : Set RoundThree} {u : Angle ≃ₜ K} {x y : RoundThree}
variable {a b : Ball → RoundThree}

def Runs (u : Angle ≃ₜ K) (a : Ball → RoundThree)
    (D : Strands α V) (w : α → Bool → Bool) :=
  ∀ i r, ∃ f : I → K, Ordered u (f ∘ LocalCrossing.orient (w i r)) ∧
    ∀ t, (f t).val = a (D.run i r t)

theorem Runs.ends {D : Strands α V} {w} (h : Runs u a D w) (i r) :
    Enters u (a '' V) (a (D.run i r 0)) (w i r) ∧
    Enters u (a '' V) (a (D.run i r 1)) (!(w i r)) := by
  obtain ⟨f,c,t⟩ := h i r
  have z := oriented_pair c (L := a '' V) (fun s => ⟨_,D.lands i r s,(t s).symm⟩)
  rwa [t,t] at z

def along (w : α → Bool → Bool) (x : α) := w x false ^^ w x true

namespace Drawing

variable [Fintype α] (B : Drawing d α)

def FollowsArrows : Prop :=
  ∀ {K : Set RoundThree} (u : Angle ≃ₜ K) (a : Ball → RoundThree) (w : α → Bool → Bool),
    IsEmbedding a → a '' B.shape ⊆ K → Runs u a B.paths w →
    ∃ f, Arrows u a B.shape f ∧ Oriented d f (∑ i, weight (B.shade i) (along w i))

theorem empty_arrows [IsEmpty α] (k : d = .horizontal ∨ d = .vertical) :
    B.FollowsArrows := by
  intro K u a w j h _
  have g : d.wires ≠ .ring := by rcases k with rfl|rfl <;> decide
  obtain ⟨f,p,q⟩ := basic_arrows (wired_image (d.wired g) B.relative) h j u
  rw [Fintype.sum_empty]
  refine ⟨f,p,?_⟩
  rcases k with rfl|rfl
  · exact .horizontal q
  exact .vertical q

theorem single_arrows (i : Bool) : (Bracket.tile i).FollowsArrows := by
  intro K u a w _ _ t
  let f : Flow := ((w () false,w () true),(!(w () true),!(w () false)))
  have ends (r : Bool) :
      Enters u (a '' (Bracket.tile i).shape) (a (corner (false,r))) (w () r) ∧
      Enters u (a '' (Bracket.tile i).shape) (a (corner (true,!r))) (!(w () r)) := by
    have j := t.ends () r
    have x : (Bracket.tile i).paths.run () r 0 = corner (false,r) := by
      exact (thread_end i r false).trans (by simp [terminal])
    have y : (Bracket.tile i).paths.run () r 1 = corner (true,!r) := by
      exact (thread_end i r true).trans (by simp [terminal])
    rwa [x,y] at j
  refine ⟨f,?_,?_⟩
  · rintro ⟨(_|_),(_|_)⟩
    · exact (ends false).1
    · exact (ends true).1
    · exact (ends true).2
    exact (ends false).2
  rw [Fintype.sum_unique]
  have z : weight (!(i)) (along w ()) = Flow.crossingSign i f := by
    unfold f along Flow.crossingSign
    cases i <;> cases w () false <;> cases w () true <;> rfl
  change Oriented _ _ (weight (!i) (along w ()))
  rw [z]
  exact .tile i rfl

end Drawing

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
