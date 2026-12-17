import ArborescentTopology.TwistLinear

/-!
# Crossings and overpasses in the diagonal strip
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

variable {r s : ℝ}

open Winding

variable {F : Angle → Angle} {n : ℤ}

namespace Twists

variable {x y u : ℝ} {m : ℕ} {t : Fin m → Bool}

variable {c : Fin m → ℝ} {a d : ℝ} {i j : Fin m}

theorem cases_copy (b d : Bool) : b = d ∨ b = !d := by cases b <;> cases d <;> simp

theorem Spaced.coincide (p : Spaced r c) (t) (v : x ∈ Ico (0:ℝ) 2) :
    (movement r c t false x).1 = (movement r c t true x).1 ↔ ∃ i, x = c i := by
  constructor
  · intro l
    by_cases h : ∃ i, x ∈ Icc (c i-r) (c i+r)
    · obtain ⟨i,u⟩ := h
      have j := p.horizontal u t
      have k := p.vertical u t
      refine ⟨i,?_⟩
      cases w : rowCopy t i <;> simp [w] at j k <;> linarith
    obtain ⟨k,e⟩ := p.outside t v (not_exists.mp h)
    rw [e,e] at l
    cases w : even k <;> simp [sign,w] at l <;> linarith [p.pos]
  rintro ⟨i,rfl⟩
  rw [p.middle,p.middle]

theorem Spaced.levels (p : Spaced r c) (t) (i : Fin m) :
    (movement r c t (rowCopy t i) (c i)).2 = sign (!(t i)) * (r/2) ∧
    (movement r c t (!(rowCopy t i)) (c i)).2 = -(sign (!(t i)) * (r/2)) := by
  rw [p.middle,p.middle]
  cases rowCopy t i <;> cases t i <;> simp [sign]

theorem Spaced.priority (p : Spaced r c) (t) (i : Fin m) :
    let a := (movement r c t (rowCopy t i) (c i)).2
    let d := (movement r c t (!(rowCopy t i)) (c i)).2
    a ≠ d ∧ (!(t i)) = decide (d < a) := by
  simp only [(p.levels t i).1,(p.levels t i).2]
  cases t i <;> simp [sign] <;> constructor <;> linarith [p.pos]

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
