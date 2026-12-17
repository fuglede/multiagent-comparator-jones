import ArborescentTopology.StraightReading

/-!
# Isotopy invariance of the quotient for regular endpoint drawings in three-space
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

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

variable {x y : Source} {u v w t : ℝ} {k : α}

theorem Drawn.distinct (p : Drawn G D) (k) :
    G (D.atMark (k,false)) ≠ G (D.atMark (k,true)) := by
  obtain ⟨r,t,h⟩ := p.charts k
  have a : 0 ∈ Ioo (-r) r := ⟨by linarith,t⟩
  have g := (h.depth _ a _ a).1
  rw [shift_zero,shift_zero] at g
  exact fun e => g (congrArg Prod.snd e)

theorem Drawn.injective (p : Drawn G D) : Function.Injective G := by
  intro x y g
  rcases p.fibers x y (congrArg Prod.fst g) with e|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact e
  · exact False.elim (p.distinct k g)
  exact False.elim (p.distinct k g.symm)

variable [Fintype α] [Fintype β] {F : I → Source → Space} {E : Plan β}

theorem Embedded.drawn (h : Embedded F) (p : Drawn (F 0) D) (q : Drawn (F 1) E) :
    Joined D.pair E.pair := ⟨F,h,p.reads,q.reads⟩

theorem Embedded.invariant (h : Embedded F) (p : Drawn (F 0) D) (q : Drawn (F 1) E)
    {x : ℝ} (t : x ≠ 0) :
    (D.networkAt univ).value x * E.pair.denom x =
      (E.networkAt univ).value x * D.pair.denom x :=
  h.ratio p.reads q.reads t

theorem Drawn.unique (p : Drawn G D) (q : Drawn G E) :
    Joined D.pair E.pair :=
  ⟨fun _ => G,⟨p.cont.comp continuous_snd,fun _ => p.injective⟩,p.reads,q.reads⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
