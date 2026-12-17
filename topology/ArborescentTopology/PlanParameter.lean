import ArborescentTopology.PairShift

/-!
# Changing the orientation and labeling of a projected pair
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

variable {D : Plan α} {E : Plan β} {L : Source → Space}

def Plan.change (D : Plan α) (π : Equiv.Perm Bool) (v : Bool → Bool) : Plan α where
  atMark := undo π v ∘ D.atMark
  inj := (Function.LeftInverse.injective (relabel_undo π v)).comp D.inj
  east k := D.east k ^^ v (undo π v (D.atMark (k,false))).1
  north k := D.north k ^^ v (undo π v (D.atMark (k,true))).1
  over := D.over

theorem Straight.change {k} (p : Straight G D k r) (π v) :
    Straight (G ∘ relabel π v) (D.change π v) k r := by
  constructor
  · rw [travel_relabel]
    simp only [Plan.change,Function.comp_apply,relabel_undo]
    exact p.east.turn _
  · rw [travel_relabel]
    simp only [Plan.change,Function.comp_apply,relabel_undo]
    exact p.north.turn _
  · intro t h
    simp only [Plan.change,Function.comp_apply,relabel_shift,relabel_undo]
    exact p.row _ (directedTime_mem _ h)
  · intro t h
    simp only [Plan.change,Function.comp_apply,relabel_shift,relabel_undo]
    exact p.column _ (directedTime_mem _ h)
  intro x a y b
  simp only [Plan.change,Function.comp_apply,relabel_shift,relabel_undo]
  exact p.depth _ (directedTime_mem _ a) _ (directedTime_mem _ b)

theorem Drawn.change (p : Drawn G D) (π v) : Drawn (G ∘ relabel π v) (D.change π v) := by
  refine ⟨p.cont.comp (relabel_cont _ _),p.regular.relabel _ _,fun k => ?_,fun x y h => ?_⟩
  · obtain ⟨r,l,t⟩ := p.charts k
    exact ⟨r,l,t.change _ _⟩
  have a {x y} (e : relabel π v x = y) : x = undo π v y :=
    (undo_relabel π v x).symm.trans (congrArg (undo π v) e)
  rcases p.fibers _ _ h with r|⟨k,⟨i,j⟩|⟨i,j⟩⟩
  · exact .inl ((a r).trans (undo_relabel _ _ _))
  · exact .inr ⟨k,.inl ⟨a i,a j⟩⟩
  exact .inr ⟨k,.inr ⟨a i,a j⟩⟩

variable [Fintype α] [Fintype β]

theorem Drawn.ambient (p : Drawn G D) (q : Drawn L E) (t : Ambient (asLink G) (asLink L)) :
    ∃ π v, Joined D.pair (E.change π v).pair := by
  obtain ⟨π,v,h⟩ := p.deforms q t
  exact ⟨π,v,h.drawn p (q.change _ _)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
