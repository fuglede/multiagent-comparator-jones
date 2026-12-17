import ArborescentTopology.CableClock

/-!
# Disjoint small neighborhoods of a finite collection of source marks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

structure Apart (u : ι → ℝ) (r a d : ℝ) : Prop where
  left : ∀ i, a < u i-r
  right : ∀ i, u i+r < d
  split : ∀ i j, u i < u j → u i+r < u j-r

theorem eventually_apart [Finite ι] {u : ι → ℝ} (h : ∀ i, u i ∈ Ioo a d) :
    ∀ᶠ r in 𝓝 (0:ℝ), Apart u r a d := by
  have v (x y : ℝ) (l : x < y) : ∀ᶠ r in 𝓝 (0:ℝ), x+r < y-r :=
    (continuous_const.add continuous_id).continuousAt.eventually_lt
      (continuous_const.sub continuous_id).continuousAt (by simpa)
  have f : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, a < u i-r := by
    refine eventually_all.mpr fun i => ?_
    exact (gt_mem_nhds (sub_pos.mpr (h i).1)).mono fun _ e => by linarith
  have g : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, u i+r < d := by
    refine eventually_all.mpr fun i => ?_
    exact (gt_mem_nhds (sub_pos.mpr (h i).2)).mono fun _ e => by linarith
  have w : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i j, u i < u j → u i+r < u j-r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases t : u i < u j
    · exact (v _ _ t).mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (t e).elim
  exact (f.and (g.and w)).mono fun _ e => ⟨e.1,e.2.1,e.2.2⟩

theorem choose_centers (h : a < d) (m : ℕ) :
    ∃ c : Fin (m+1) → ℝ, StrictMono c ∧ ∀ i, c i ∈ Ioo a d := by
  let f (i : Fin (m+1)) := a+(i.val+1:ℝ)*((d-a)/(m+2))
  have p := sub_pos.mpr h
  refine ⟨f,fun i j l => ?_,fun i => ?_⟩
  · have g : (i.val:ℝ) < j.val := by exact_mod_cast l
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) (by positivity)) _
  have g : (i.val:ℝ) < m+1 := by exact_mod_cast i.isLt
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  rw [show f i = _ from rfl,← lt_sub_iff_add_lt',← mul_div_assoc]
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
