import ArborescentTopology.GaussInsertion

/-!
# Exchanging two local knot patches with the same exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {n m : ℕ} {D E : PairData} {A B : Network}
    {L : PatchList Bool n} {R : PatchList Bool m}

def openPair (D : PairData) (A B : Network) (b : Bool) (t : B.value 1 = 2) : PairData :=
  ⟨A,fun i => if i = b then B else D.part i,by
    intro i
    split
    · exact t
    exact D.knot i⟩

theorem local_rejoin (t : B.value 1 = 2) (l : Single L)
    (u : TiesIn L A E.both) (v : TiesIn L B (E.part b))
    (w : Move (D.part (!b)) (E.part (!b))) : Model.Local (openPair D A B b t) E := by
  refine ⟨_,L,b,l,u,?_,?_⟩
  · simpa only [openPair,ite_true] using v
  simpa [openPair] using w

theorem local_replace (t : B.value 1 = 2) (l : Single L) (r : Single R)
    (u : TiesIn L A D.both) (v : TiesIn L B (D.part b))
    (x : TiesIn R A E.both) (y : TiesIn R B (E.part b))
    (w : Move (D.part (!b)) (E.part (!b))) : LocalChange D E :=
  .trans (.symm (.basic (.inr (local_rejoin (D:=D) t l u v (.refl _)))))
    (.basic (.inr (local_rejoin t r x y w)))

variable [Fintype α] [Fintype β] {f : α → β} {z : α × Bool → Source} {w : β × Bool → Source}
    {y : α × Bool} {c d : β → Bool}

theorem RunIn.second (h : RunIn f z w y) (S : Set Bool)
    (t : ∀ i, i ∉ range f → c i = d i) :
    TiesIn (cutList (order z) y (d ∘ f) false true)
      (punctured S f z w y c) (gauss S w d) := by
  rw [punctured_eq S z w y t]
  exact h.ties S d

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
