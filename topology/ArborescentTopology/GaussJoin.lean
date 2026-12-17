import ArborescentTopology.GaussPatch

/-!
# Identifying one common edge between an open circuit and its exterior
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

variable [Fintype α] {π : Equiv.Perm (α × Bool)} {y : α × Bool}
    {o : ι → κ} {u : α × Bool → κ} {a d : ι}

structure OneEdge (o : ι → κ) (u : α × Bool → κ) (d : ι) (y : α × Bool) : Prop where
  outer : Function.Injective o
  inner : Function.Injective u
  common : ∀ i j, o i = u j ↔ i = d ∧ j = y
  cover : ∀ z, z ∈ range o ∨ z ∈ range u

def unionName (o : ι → κ) (u : α × Bool → κ) : ι ⊕ Fin (countVisits α) → κ :=
  Sum.elim o (u ∘ (Fintype.equivFin _).symm)

theorem union_inside (o : ι → κ) (u : α × Bool → κ) (x) :
    unionName o u (insideName ι x) = u x := by simp [unionName,insideName]

theorem OneEdge.onto (h : OneEdge o u d y) : Function.Surjective (unionName o u) := by
  intro z
  rcases h.cover z with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact ⟨inl i,rfl⟩
  exact ⟨insideName ι j,union_inside o u j⟩

theorem OneEdge.fibers (h : OneEdge o u d y)
    {g : ι ⊕ Fin (countVisits α) → β} (t : g (insideName ι y) = g (inl d)) :
    ∀ x z, unionName o u x = unionName o u z → g x = g z := by
  have v (x) : ∃ j, (inr x : ι ⊕ Fin (countVisits α)) = insideName ι j :=
    ⟨(Fintype.equivFin _).symm x,by simp [insideName]⟩
  have w (i j) (p : unionName o u (inl i) = unionName o u (insideName ι j)) :
      g (inl i) = g (insideName ι j) := by
    rw [union_inside] at p
    obtain ⟨rfl,rfl⟩ := (h.common _ _).mp p
    exact t.symm
  rintro (i|i) (j|j) e
  · exact congrArg (g ∘ inl) (h.outer e)
  · obtain ⟨k,b⟩ := v j
    rw [b] at e ⊢
    exact w _ _ e
  · obtain ⟨k,b⟩ := v i
    rw [b] at e ⊢
    exact (w _ _ e.symm).symm
  exact congrArg (g ∘ inr) ((Fintype.equivFin _).symm.injective (h.inner e))

theorem OneEdge.labels (h : OneEdge o u d y) (A : List (Gate ι))
    (p : ∀ {β : Type} (f : ι → β), Tied A f) (π a c) :
    WireLabels (cutList π y c a d ++ A.map (Gate.map inl)) (unionName o u) := by
  refine ⟨h.onto,?_,fun g t => h.fibers (Tied.wire_cons.mp t).1⟩
  rw [Tied.append,cutList,Tied.wire_cons,Tied.map_iff,union_inside]
  exact ⟨⟨((h.common _ _).mpr ⟨rfl,rfl⟩).symm,gateList_tied _ _ _ _⟩,p _⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
