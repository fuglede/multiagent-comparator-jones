import ArborescentTopology.BendCross

/-!
# Straighten every crossing and a free base arc by ambient isotopy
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

theorem straighten (p : Charted F m s) (S : Finset (Fin n)) :
    ∃ G, Marked G m s ∧ Ambient (knot F) (knot G) ∧
      (∀ j ∈ S, ∀ b, LinearAt G (m (j,b)) (unitAxis b)) ∧
      ∀ j ∉ S, ChartsAt G m j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨F,p.toMarked,ambient_refl _,by simp,fun j _ => p.axes j⟩
  | @insert i S k ih =>
    obtain ⟨H,q,v,t,l⟩ := ih
    obtain ⟨G,r,e,f,w⟩ := crossing q i (l _ k)
    refine ⟨G,r,v.trans e,fun j h b => ?_,fun j h => ?_⟩
    · rcases Finset.mem_insert.mp h with rfl|u
      · exact f b
      exact (w j (by rintro rfl;exact k u) b).linear (t _ u b)
    simp only [Finset.mem_insert,not_or] at h
    exact chart_transfer (l _ h.2) (w j h.1)

structure Based (F : Angle → Space) (m : Visit n → Angle) (s : Fin n → Bool)
    (a : Angle) : Prop extends Marked F m s where
  free : a ∉ range m
  base : LinearAt F a (1,1)
  axes : ∀ i, ∀ b, LinearAt F (m (i,b)) (unitAxis b)

theorem based_at (p : Charted F m s) (h : a ∉ range m) :
    ∃ G, Based G m s a ∧ Ambient (knot F) (knot G) := by
  obtain ⟨H,q,v,t,_⟩ := straighten p Finset.univ
  obtain ⟨G,r,y,f,w⟩ := solo q h
  exact ⟨G,⟨r,h,f,fun i b => (w _).linear (t i (Finset.mem_univ _) b)⟩,v.trans y⟩

theorem based (p : Charted F m s) :
    ∃ G a, Based G m s a ∧ Ambient (knot F) (knot G) := by
  obtain ⟨a,h⟩ := (finite_range m).exists_notMem
  obtain ⟨G,g⟩ := based_at p h
  exact ⟨G,a,g⟩

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
