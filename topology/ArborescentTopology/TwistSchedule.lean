import ArborescentTopology.TwistHand

/-!
# Continuous rotations confined to disjoint intervals of a straight segment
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

def ramp (r a x : ℝ) := max 0 (min 1 ((x-a+r)/(2*r)))

theorem ramp_mem (r a x) : ramp r a x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem ramp_before (p : 0 < r) (q : x ≤ a-r) : ramp r a x = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_after (p : 0 < r) (q : a+r ≤ x) : ramp r a x = 1 := by
  have t : 1 ≤ (x-a+r)/(2*r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [ramp,min_eq_left t,max_eq_right zero_le_one]

theorem ramp_during (p : 0 < r) (q : x ∈ Icc (a-r) (a+r)) :
    ramp r a x = (x-a+r)/(2*r) := by
  rw [ramp,min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith [q.2])),
    max_eq_right (div_nonneg (by linarith [q.1]) (by positivity))]

def schedule (r : ℝ) (c : Fin m → ℝ) (t : Fin m → Bool) (x : ℝ) :=
  ∑ i, (sense (t i):ℝ) * ramp r (c i) x

theorem schedule_cont (r : ℝ) (c : Fin m → ℝ) (t) : Continuous (schedule r c t) := by
  unfold schedule ramp
  fun_prop

structure Spaced (r : ℝ) (c : Fin m → ℝ) : Prop where
  pos : 0 < r
  start : ∀ i, 0 < c i - r
  stop : ∀ i, c i + r < 2
  gap : ∀ i j, i < j → c i + r < c j - r

theorem Spaced.before (p : Spaced r c) (t) (l : ∀ i, x ≤ c i - r) :
    schedule r c t x = 0 := by
  simp [schedule,fun i => ramp_before p.pos (l i)]

theorem Spaced.after (p : Spaced r c) (t) (l : ∀ i, c i + r ≤ x) :
    schedule r c t x = sum t := by
  simp [schedule,sum,fun i => ramp_after p.pos (l i)]

theorem Spaced.ends (p : Spaced r c) (w : sum t = 2*n) :
    schedule r c t 2 = schedule r c t 0 + 2*n := by
  rw [p.before t (fun i => (p.start i).le),p.after t (fun i => (p.stop i).le),w]
  norm_num

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
