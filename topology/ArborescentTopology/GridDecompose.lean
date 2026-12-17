import ArborescentTopology.GridAdjacent

/-!
# The three kinds of adjacent exchanges that suffice along an isotopy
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

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ}

theorem Around.combine {R : Index N → Space} (p : Around C ρ P) (q : Around C ρ Q)
    (w : ∀ s : Axis, s.get ∘ R = s.get ∘ P ∨ s.get ∘ R = s.get ∘ Q) : Around C ρ R := by
  constructor
  · rw [axis_generic]
    intro s
    rcases w s with v|v
    · rw [v]
      exact axis_generic.mp p.1 s
    rw [v]
    exact axis_generic.mp q.1 s
  apply p.2.interpolate q.2
  intro j
  rw [Axis.box_iff]
  intro s
  rcases w s with u|u
  · rw [show s.get (R j) = s.get (P j) from congrFun u j]
    exact left_mem_uIcc
  rw [show s.get (R j) = s.get (Q j) from congrFun u j]
  exact right_mem_uIcc

theorem Around.slides [NeZero N] (p : Around C ρ P) (q : Around C ρ Q)
    (h : ∀ j, j ≠ i → P j = Q j) : Slides C ρ i P Q := by
  let R (j) : Space := (((Q j).1.1,(P j).1.2),(P j).2)
  let T (j) : Space := ((Q j).1,(P j).2)
  have r : Around C ρ R := p.combine q (by intro s;cases s <;> first | exact .inl rfl | exact .inr rfl)
  have t : Around C ρ T := p.combine q (by intro s;cases s <;> first | exact .inl rfl | exact .inr rfl)
  have a : Along P R i .x := by
    constructor
    · intro j e
      simp only [R,h _ e,Prod.mk.eta]
    intro s k
    cases s <;> first | rfl | exact False.elim (k rfl)
  have b : Along R T i .y := by
    constructor
    · intro j e
      simp only [R,T,h _ e,Prod.mk.eta]
    intro s k
    cases s <;> first | rfl | exact False.elim (k rfl)
  have c : Along T Q i .z := by
    constructor
    · intro j e
      simp only [T,h _ e,Prod.mk.eta]
    intro s k
    cases s <;> first | rfl | exact False.elim (k rfl)
  exact .append (a.slides p r) (.append (b.slides r t) (c.slides t q))

theorem StepAt.slides [NeZero N] (h : StepAt n i P Q) :
    ∃ (C : Index N → Space) (ρ : ℝ), 0 < ρ ∧
      Shells (fun j => Metric.ball (C j) ρ) i (C i) ρ n 1 (1/2) ∧ Slides C ρ i P Q := by
  obtain ⟨p,q,_,v,C,r,s,u,w,t⟩ := h
  exact ⟨C,r,s,t,Around.slides ⟨p,u⟩ ⟨q,w⟩ v⟩

theorem Along.order_other (h : Along P Q i s) {r : Axis} (e : r ≠ s) (j) :
    r.get (P j) = r.get (Q j) := by
  by_cases k : j = i
  · subst j
    exact h.2 r e
  rw [h.1 _ k]

theorem Along.order_same (h : Along P Q i s) (p : Generic P) (q : Generic Q)
    {k l} (t : k ∉ Passed P Q i s) (u : l ∉ Passed P Q i s) :
    s.get (P k) < s.get (P l) ↔ s.get (Q k) < s.get (Q l) := by
  have v (j) (y : j ≠ i) (a : j ∉ Passed P Q i s) :
      s.get (P i) < s.get (P j) ↔ s.get (Q i) < s.get (Q j) := by
    have d : s.get (P i) ≠ s.get (P j) := (axis_generic.mp p s).ne (Ne.symm y)
    have g : s.get (Q i) ≠ s.get (Q j) := (axis_generic.mp q s).ne (Ne.symm y)
    rw [← h.1 _ y] at g ⊢
    constructor
    · intro b
      by_contra f
      exact a ⟨y,.inl ⟨b,(le_of_not_gt f).lt_of_ne g.symm⟩⟩
    intro b
    by_contra f
    exact a ⟨y,.inr ⟨b,(le_of_not_gt f).lt_of_ne d.symm⟩⟩
  by_cases a : k = i <;> by_cases b : l = i
  · simp [a,b]
  · subst k
    exact v _ b u
  · subst l
    have d : s.get (P k) ≠ s.get (P i) := (axis_generic.mp p s).ne a
    have g : s.get (Q k) ≠ s.get (Q i) := (axis_generic.mp q s).ne a
    rw [lt_iff_le_and_ne,lt_iff_le_and_ne (a := s.get (Q k))]
    exact and_congr (by rw [← not_lt,← not_lt (a:=s.get (Q i)),v _ a t]) (iff_of_true d g)
  rw [h.1 _ a,h.1 _ b]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
