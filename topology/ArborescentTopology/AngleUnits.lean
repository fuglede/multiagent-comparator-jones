import ArborescentTopology.AnglePeriods

/-!
# Recognition of the two unit longitude or meridian classes
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open Winding

variable {a b d n m : ℤ} {w : Torus → Angle}

def timesAngle (n : ℤ) (z : Angle) := n • z

theorem circle_class {u : Angle → Angle} (p : Continuous u) :
    ∃ n, SameClass u (timesAngle n) := Winding.peel p

theorem unique_degree (h : SameClass (timesAngle n) (timesAngle m)) : n = m := by
  obtain ⟨f,c,t⟩ := h
  exact sub_eq_zero.mp (zero_degree c (n:=n-m) (fun z => by rw [sub_smul];exact t z))

theorem class_id : SameClass (id : Angle → Angle) (timesAngle 1) := by
  rw [show timesAngle 1 = id by funext z;exact one_smul _ _]
  exact SameClass.refl _

theorem class_constant (z : Angle) : SameClass (fun _ : Angle => z) (timesAngle 0) := by
  obtain ⟨t,rfl⟩ := phase_quotient.surjective z
  exact ⟨fun _ => t,continuous_const,by simp [timesAngle]⟩

theorem class_homeo (e : Angle ≃ₜ Angle) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ SameClass (⇑e) (timesAngle i) := by
  obtain ⟨b,F,c,_,g,h⟩ := circle_path e
  have t := SameClass.homotopy (Function.uncurry F) c (u:=e) (v:=turnBack b)
    (congrFun g) (congrFun h)
  cases b
  · exact ⟨1,.inl rfl,t.trans class_id⟩
  refine ⟨-1,.inr rfl,?_⟩
  rwa [show timesAngle (-1) = turnBack true by funext z;exact neg_one_smul _ _]

theorem class_meridian (h : SameClass w (Graph.form 0 n)) (k : n = 1 ∨ n = -1) :
    UnitMeridian w := by
  obtain ⟨g,c,l⟩ := h
  rcases k with rfl|rfl
  · left
    refine ⟨g,c,fun z => ?_⟩
    rw [l]
    simp [Graph.form]
  right
  refine ⟨fun z => -g z,c.neg,fun z => ?_⟩
  change -w z = z.2 + -phase (g z)
  rw [l]
  simp [Graph.form]

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
