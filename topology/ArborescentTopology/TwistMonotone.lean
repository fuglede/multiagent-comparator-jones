import ArborescentTopology.TwistCharts

/-!
# Strict travel in at least one coordinate throughout the diagonal strip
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

variable {G : Source → Space} {w : Space} {b : Bool}

theorem Spaced.closest [Nonempty (Fin m)] (p : Spaced r c) (x : ℝ) :
    ∃ i, Near r c i x := by
  obtain ⟨i,u⟩ := Finite.exists_min (fun j => |c j-x|)
  refine ⟨i,?_,?_⟩
  · intro j h
    have := p.gap j i h
    have l := u j
    rw [abs_le] at l
    rcases le_total (c j-x) 0 with k|k
    · rw [abs_of_nonpos k] at l
      linarith [l.2]
    rw [abs_of_nonneg k] at l
    linarith [l.2,p.pos]
  intro j h
  have := p.gap i j h
  have l := u j
  rw [abs_le] at l
  rcases le_total (c j-x) 0 with k|k
  · rw [abs_of_nonpos k] at l
    linarith [l.1,p.pos]
  rw [abs_of_nonneg k] at l
  linarith [l.1]

theorem ramp_mono (p : 0 < r) (a : ℝ) : Monotone (ramp r a) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (by linarith) (by linarith)))

theorem Near.mono (p : Near r c i x) (q : Near r c i y) (l : 0 < r)
    (u : x ∈ Ico (0:ℝ) 2) (v : y ∈ Ico (0:ℝ) 2) (j : x < y) (t) :
    (Twists.movement r c t (rowCopy t i) y).1 ≤ (Twists.movement r c t (rowCopy t i) x).1 ∧
    (Twists.movement r c t (!(rowCopy t i)) x).1 ≤ (Twists.movement r c t (!(rowCopy t i)) y).1 := by
  have z := mul_le_mul_of_nonneg_left (ramp_mono l (c i) j.le) l.le
  rw [p.movement l u,q.movement l v,p.movement l u,q.movement l v]
  unfold rowCopy
  cases even (priorTurns t i) <;> constructor <;>
    simp only [sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] <;> linarith

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
