import ArborescentTopology.TwistOffset

/-!
# Within a half turn one copy is horizontal and the other vertical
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

def rowCopy (t : Fin m → Bool) (i : Fin m) := even (priorTurns t i)

theorem Spaced.inside (p : Spaced r c) (h : x ∈ Icc (c i-r) (c i+r)) :
    x ∈ Ico (0:ℝ) 2 :=
  ⟨((p.start i).le.trans h.1),h.2.trans_lt (p.stop i)⟩

theorem ramp_linear (p : 0 < r) (q : x ∈ Icc (a-r) (a+r)) :
    r*(1-2*ramp r a x) = a-x := by
  rw [ramp_during p q]
  field_simp
  ring

theorem Spaced.horizontal (p : Spaced r c) (h : x ∈ Icc (c i-r) (c i+r)) (t) :
    (movement r c t (rowCopy t i) x).1 = c i-x := by
  rw [(p.near h).movement p.pos (p.inside h)]
  simp only [ramp_linear p.pos h,rowCopy]
  cases even (priorTurns t i) <;> simp [sign]

theorem Spaced.vertical (p : Spaced r c) (h : x ∈ Icc (c i-r) (c i+r)) (t) :
    (movement r c t (!(rowCopy t i)) x).1 = x-c i := by
  rw [(p.near h).movement p.pos (p.inside h)]
  simp only [ramp_linear p.pos h,rowCopy]
  cases even (priorTurns t i) <;> simp [sign]

theorem Spaced.middle (p : Spaced r c) (i : Fin m) (t) (b : Bool) :
    movement r c t b (c i) = (0,sign b * sign (rowCopy t i) * sign (!(t i)) * (r/2)) := by
  have v : c i ∈ Icc (c i-r) (c i+r) := ⟨by linarith [p.pos],by linarith [p.pos]⟩
  have l : ramp r (c i) (c i) = 1/2 := by
    rw [ramp_during p.pos v]
    have := p.pos
    field_simp
    ring
  rw [(p.near v).movement p.pos (p.inside v)]
  simp only [l,rowCopy]
  norm_num
  left
  ring

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
