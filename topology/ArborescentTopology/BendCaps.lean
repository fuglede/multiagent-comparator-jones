import ArborescentTopology.BendLevel

/-!
# Ambient isotope disjoint upper and lower caps, fixing the middle slab
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

variable {α : Type} {o : α → Bool} {f g : α → Bool → I → Plane}

theorem levels (c : ∀ i, Peak (f i)) (d : ∀ i, Peak (g i))
    (p : Function.Injective o) (e : ∀ i b, f i b 0 = g i b 0) :
    ∃ H : Bool → Isotopy Plane, (∀ a x, (H a).atTime 0 x = x) ∧
      ∀ i b t, (H (o i)).atTime t (f i b t) = g i b t := by
  have v (a : Bool) : ∃ K : Isotopy Plane, (∀ x, K.atTime 0 x = x) ∧
      ∀ i, o i = a → ∀ b t, K.atTime t (f i b t) = g i b t := by
    by_cases h : a ∈ range o
    · obtain ⟨i,rfl⟩ := h
      refine ⟨matchPeak (c i) (d i),matchPeak_base _ _ (e i),fun j k => ?_⟩
      rw [p k]
      exact matchPeak_leg _ _
    exact ⟨⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd⟩,
      fun _ => rfl,fun i k => (h ⟨i,k⟩).elim⟩
  choose H j k using v
  exact ⟨H,j,fun i => k _ i rfl⟩

theorem ends_pin {H : Bool → Isotopy Plane} (h : ∀ a x, (H a).atTime 0 x = x)
    (b t x) : (ends H).atTime 1 (x,pin b t) = ((H b).atTime t x,pin b t) := by
  cases b <;> simp only [ends_apply,one_mul,pin_level,other_level (show true ≠ false by decide),
    other_level Bool.false_ne_true,h]

def Related (o : α → Bool) (f g : α → Bool → I → Plane) (x y : Space) :=
  (|x.2| ≤ 1 ∧ x = y) ∨ ∃ i b t, x = (f i b t,pin (o i) t) ∧ y = (g i b t,pin (o i) t)

theorem caps (c : ∀ i, Peak (f i)) (d : ∀ i, Peak (g i))
    (p : Function.Injective o) (e : ∀ i b, f i b 0 = g i b 0)
    (l : ∀ z, Related o f g (F z) (G z)) :
    Ambient (knot F) (knot G) := by
  obtain ⟨H,h,v⟩ := levels c d p e
  apply spatial
  refine ⟨ends H,fun x => by simp only [ends_apply,zero_mul,h],?_⟩
  rw [← range_comp]
  apply congrArg range
  funext z
  rw [Function.comp_apply]
  rcases l z with ⟨k,w⟩|⟨i,b,t,y,u⟩
  · rw [ends_apply,middle_level k,middle_level k,mul_zero,h,h,Prod.mk.eta,w]
  rw [y,u,ends_pin h,v]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
