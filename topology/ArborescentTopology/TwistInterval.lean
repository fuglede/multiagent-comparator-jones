import ArborescentTopology.TwistSchedule

/-!
# Isolating the current half turn and counting preceding turns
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

def priorTurns (t : Fin m → Bool) (i : Fin m) :=
  ∑ j : Fin m, if j < i then sense (t j) else 0

def Near (r : ℝ) (c : Fin m → ℝ) (i : Fin m) (x : ℝ) :=
  (∀ j, j < i → c j+r < x) ∧ (∀ j, i < j → x < c j-r)

theorem Spaced.near (p : Spaced r c) (h : x ∈ Icc (c i-r) (c i+r)) :
    Near r c i x :=
  ⟨fun _ a => (p.gap _ _ a).trans_le h.1,fun _ a => h.2.trans_lt (p.gap _ _ a)⟩

theorem Near.eventually (p : Near r c i x) : ∀ᶠ y in 𝓝 x, Near r c i y := by
  refine (eventually_all.mpr (fun j => ?_)).and (eventually_all.mpr (fun j => ?_))
  · by_cases h : j < i
    · exact (lt_mem_nhds (p.1 j h)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (h e).elim
  by_cases h : i < j
  · exact (gt_mem_nhds (p.2 j h)).mono fun _ e _ => e
  exact Eventually.of_forall fun _ e => (h e).elim

theorem Near.angle (p : Near r c i x) (h : 0 < r) (t) :
    schedule r c t x = (priorTurns t i:ℝ) + sign (!(t i))*ramp r (c i) x := by
  unfold schedule priorTurns
  rw [Int.cast_sum,← sense_eq]
  let f (j : Fin m) := (sense (t j):ℝ)*ramp r (c j) x
  have g : (∑ j, if j = i then f i else 0) = f i := by simp
  change _ = _ + f i
  rw [← g,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with a|rfl|a
  · simp [a,a.ne,ramp_after h (p.1 j a).le]
  · simp [f]
  simp [a.not_gt,a.ne',ramp_before h (p.2 j a).le]

theorem Spaced.flat (p : Spaced r c) (t) (l : ∀ i, x ∉ Icc (c i-r) (c i+r)) :
    ∃ k : ℤ, schedule r c t x = k := by
  refine ⟨∑ i, if c i+r < x then sense (t i) else 0,?_⟩
  rw [schedule,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : c i+r < x
  · simp [h,ramp_after p.pos h.le]
  have u := not_le.mp (fun v => l i ⟨v,le_of_not_gt h⟩)
  simp [h,ramp_before p.pos u.le]

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
