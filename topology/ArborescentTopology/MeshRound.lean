import ArborescentTopology.MeshSpread

/-!
# Rounding the fine mesh down to the preceding coarse sample
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {M N : ℕ} [NeZero M] [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

def clockAt (i : Index N) := (i.2.val : ℝ) * width N

def roundTo (M : ℕ) (i : Index N) : Index M :=
  (i.1,((⌊clockAt i / width M⌋₊ : ℕ) : ZMod M))

omit [NeZero M] in
theorem clock_bounds (i : Index N) : clockAt i ∈ Ico (0:ℝ) 2 :=
  ⟨mul_nonneg (by positivity) (width_pos N).le,
    (mul_lt_mul_of_pos_right (show (i.2.val:ℝ) < N by exact_mod_cast i.2.val_lt)
      (width_pos N)).trans_eq (width_mul N)⟩

theorem round_val (M) [NeZero M] (i : Index N) :
    (roundTo M i).2.val = ⌊clockAt i / width M⌋₊ := by
  have a : ⌊clockAt i / width M⌋₊ < M := by
    rw [Nat.floor_lt (div_nonneg (clock_bounds i).1 (width_pos M).le),
      div_lt_iff₀ (width_pos M),width_mul]
    exact (clock_bounds i).2
  exact (ZMod.val_natCast M _).trans (Nat.mod_eq_of_lt a)

theorem round_spec (M) [NeZero M] (i : Index N) :
    clockAt (roundTo M i) ≤ clockAt i ∧ clockAt i < clockAt (roundTo M i) + width M := by
  have t := (Nat.floor_eq_iff (div_nonneg (clock_bounds i).1 (width_pos M).le)).mp
    (round_val M i).symm
  rw [le_div_iff₀ (width_pos M),div_lt_iff₀ (width_pos M),add_mul,one_mul] at t
  exact t

omit [NeZero N] in
theorem width_mono (a : M ≤ N) : width N ≤ width M :=
  div_le_div_of_nonneg_left (by norm_num)
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)) (by exact_mod_cast a)

theorem round_surj (a : M ≤ N) : Function.Surjective (roundTo (N:=N) M) := by
  intro k
  let l := ⌈clockAt k / width N⌉₊
  have t : clockAt k ≤ (l:ℝ)*width N :=
    (div_le_iff₀ (width_pos N)).mp (Nat.le_ceil _)
  have w : (l:ℝ)*width N < clockAt k + width M := by
    have d := Nat.ceil_lt_add_one (div_nonneg (clock_bounds k).1 (width_pos N).le)
    have g := mul_lt_mul_of_pos_right d (width_pos N)
    rw [add_mul,div_mul_cancel₀ _ (width_pos N).ne',one_mul] at g
    exact g.trans_le (by gcongr;exact width_mono a)
  have u : clockAt k + width M ≤ 2 := by
    rw [clockAt,← add_one_mul,← width_mul M]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.2.val_lt) (width_pos M).le
  have v : l < N := by
    have d := (mul_lt_mul_iff_left₀ (width_pos N)).mp ((w.trans_le u).trans_eq (width_mul N).symm)
    exact_mod_cast d
  let i : Index N := (k.1,l)
  have e : clockAt i = (l:ℝ)*width N := by simp [clockAt,i,ZMod.val_natCast,Nat.mod_eq_of_lt v]
  refine ⟨i,Prod.ext rfl (ZMod.val_injective M ?_)⟩
  rw [round_val,Nat.floor_eq_iff (div_nonneg (clock_bounds i).1 (width_pos M).le),
    le_div_iff₀ (width_pos M),div_lt_iff₀ (width_pos M),e,add_mul,one_mul]
  exact ⟨t,w⟩

theorem round_blocks (v : 1 < M) (a : M ≤ N) : Blocks (roundTo (N:=N) M) := by
  refine ⟨v,v.trans_le a,fun _ => rfl,round_surj a,fun i j _ h => ?_⟩
  rw [round_val,round_val]
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h) (width_pos N).le) (width_pos M).le

theorem round_near (M) [NeZero M] (i : Index N) :
    loc i ∈ arc (loc (roundTo M i)) (width M) := by
  have t := round_spec M i
  refine ⟨clockAt i - clockAt (roundTo M i),⟨by linarith [width_pos M,t.1],by linarith [t.2]⟩,?_⟩
  change (i.1,phase (clockAt (roundTo M i)) +
    (phase (clockAt i) - phase (clockAt (roundTo M i)))) = (i.1,phase (clockAt i))
  rw [add_sub_cancel]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
