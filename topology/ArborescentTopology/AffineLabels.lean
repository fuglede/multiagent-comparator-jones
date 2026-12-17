import ArborescentTopology.SmoothingChanges

/-!
# Affine labels on the meridians and their changes at a crossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

variable {B : PlanarData π R} {c : Fin n → Bool}

namespace Coloring

variable {E : Type} [AddCommGroup E] [Module ℚ E]

variable (D : Digraph R (Visit n)) (T : E →ₗ[ℚ] E) (f : R → E)

def difference (v : Visit n) := f (D.head v) - f (D.tail v)

def label (v : Visit n) := f (D.head v) - T (f (D.tail v))

/-- The two overcrossing meridians agree. -/
def Rule (π : Equiv.Perm (Visit n)) (r : Visit n → E) : Prop :=
  ∀ i, r (π.symm (i,false)) = r (i,false)

variable {D T f}

theorem incoming_ends (h : B.Coherent c) (v) :
    (B.graph c).tail (π.symm v) = (PlanarData.reverse (c v.1) (B.arm v false)).1 ∧
    (B.graph c).head (π.symm v) = (PlanarData.reverse (c v.1) (B.arm v false)).2 :=
  ⟨congrArg Prod.fst (h.at_end v),congrArg Prod.snd (h.at_end v)⟩

open PlanarData (graph reverse arm)

omit [Module ℚ E] in
theorem flow (h : B.Coherent c) (f : R → E) : Flow π (difference (B.graph c) f) := by
  intro i
  simp only [difference,fun v => (incoming_ends h v).1,fun v => (incoming_ends h v).2]
  cases w : c i <;> simp [graph,reverse,arm,w]

theorem jump_label (h : B.Coherent c) (T : E →ₗ[ℚ] E) (f : R → E) (i : Fin n) :
    ∃ v w, jump π (difference (B.graph c) f) i =
      label (B.graph c) T f v - label (B.graph c) T f w := by
  cases t : c i
  · refine ⟨(i,false),π.symm (i,true),?_⟩
    simp only [jump,difference,label,fun v => (incoming_ends h v).1,fun v => (incoming_ends h v).2]
    simp [graph,reverse,arm,t]
  refine ⟨π.symm (i,false),(i,true),?_⟩
  simp only [jump,difference,label,fun v => (incoming_ends h v).1,fun v => (incoming_ends h v).2]
  simp [graph,reverse,arm,t]

theorem change (h : B.Coherent c) (a : Rule π (label (B.graph c) T f)) (i : Fin n) :
    label (B.graph c) T f (i,true) - label (B.graph c) T f (π.symm (i,true)) =
    (LinearMap.id - T : E →ₗ[ℚ] E) (PlanarData.adjust (c i) (jump π (difference (B.graph c) f) i)) := by
  have t := a i
  simp only [jump,difference,label,fun v => (incoming_ends h v).1,fun v => (incoming_ends h v).2] at t ⊢
  cases w : c i <;> simp [graph,reverse,arm,w,PlanarData.adjust] at t ⊢
  · rw [← sub_eq_zero] at t
    exact sub_eq_zero.mp (by convert t using 1;abel)
  rw [← sub_eq_zero] at t
  exact sub_eq_zero.mp (by convert t using 1;abel)

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
