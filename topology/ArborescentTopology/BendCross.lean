import ArborescentTopology.BendSite

/-!
# Straighten one marked crossing and retain the other local charts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

def unitAxis (b : Bool) := Sense.line b 1

def visits (m : Visit n → Angle) (i : Fin n) (b : Bool) := m (i,b)

theorem at_crossing (p : Marked F m s) (i : Fin n) :
    Site F m s (F (m (i,false))).1 (visits m i) (fun b => upper s (i,b)) := by
  refine ⟨p,fun b c t => congrArg Prod.snd (p.distinct t),?_,
    fun _ _ e => congrArg (upper s) (p.distinct e),fun v => ⟨fun h => ?_,?_⟩⟩
  · intro a b e
    cases t : s i <;> cases a <;> cases b <;> simp [upper,t] at e ⊢
  · rcases p.fibers _ _ h with rfl'|⟨j,⟨t,e⟩|⟨t,e⟩⟩
    · exact ⟨false,rfl'.symm⟩
    · exact (Bool.false_ne_true (congrArg Prod.snd (p.distinct e))).elim
    have r : i = j := congrArg Prod.fst (p.distinct e)
    exact ⟨true,by rw [r];exact t.symm⟩
  rintro ⟨b,rfl⟩
  cases b
  · rfl
  exact (p.crosses i).symm

theorem crossing (p : Marked F m s) (i : Fin n) (q : ChartsAt F m i) :
    ∃ G, Marked G m s ∧ Ambient (knot F) (knot G) ∧
      (∀ b, LinearAt G (m (i,b)) (unitAxis b)) ∧
      ∀ j, j ≠ i → ∀ b, Unchanged F G (m (j,b)) := by
  obtain ⟨Q,t,l⟩ := q
  have g : ∀ b, (F (visits m i b)).1 = (F (m (i,false))).1 := by
    intro b
    cases b
    · rfl
    exact (p.crosses i).symm
  have e (k : Bool × Bool) : axes k = sign k.2 • unitAxis k.1 := by
    rcases k with ⟨_|_,b⟩ <;> ext <;> simp [axes,unitAxis,Sense.line]
  obtain ⟨G,a,y,u,f⟩ := (at_crossing p i).redraw unitAxis e (junction p.cont t g l)
  refine ⟨G,a,y,u,fun j v b => f (j,b) ?_⟩
  rintro ⟨k,h⟩
  exact v (congrArg Prod.fst (p.distinct h.symm))

theorem chart_transfer {i : Fin n} (p : ChartsAt F m i)
    (q : ∀ b, Unchanged F G (m (i,b))) : ChartsAt G m i := by
  obtain ⟨Q,h,l⟩ := p
  refine ⟨Q,by rw [(q false).at_center];exact h,fun b => ?_⟩
  filter_upwards [q b,l b] with u e t
  rw [e]
  exact t

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
