import ArborescentTopology.MotionTime

/-!
# Cyclic meshes of the two source circles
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

abbrev Index (N : ℕ) := Bool × ZMod N

variable {N : ℕ} [NeZero N] {z : Source} {s : ℝ} {i j : Index N}

def width (N : ℕ) := 2 / (N : ℝ)

def loc (i : Index N) : Source := (i.1,phase (i.2.val * width N))

def add (i : Index N) (k : ℤ) : Index N := (i.1,i.2+k)

theorem width_pos (N : ℕ) [NeZero N] : 0 < width N := by
  unfold width
  exact div_pos (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

theorem width_mul (N : ℕ) [NeZero N] : (N:ℝ) * width N = 2 := by
  have t : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold width
  field_simp

theorem loc_eq (j : Index N) (k : ℤ) (p : (k : ZMod N) = j.2) :
    loc j = (j.1,phase (k * width N)) := by
  refine Prod.ext rfl (phase_iff.mpr ?_)
  have t : (k : ZMod N) = ((j.2.val : ℤ) : ZMod N) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using p
  obtain ⟨l,w⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp t
  refine ⟨l,?_⟩
  have u : (j.2.val : ℝ) - (k:ℝ) = N * (l:ℝ) := by exact_mod_cast w
  linear_combination width N * u + (l:ℝ) * width_mul N

theorem loc_add (i : Index N) (k : ℤ) :
    loc (add i k) = shift (loc i) (k * width N) := by
  rw [loc_eq _ (i.2.val+k) (by simp [add])]
  simp [add,loc,shift,phase,add_mul]

omit [NeZero N] in
theorem index_zero (i : Index N) : add i 0 = i := by simp [add]

omit [NeZero N] in
theorem index_add (i : Index N) (k l : ℤ) : add (add i k) l = add i (k+l) := by
  simp [add,add_assoc]

theorem index_sub (i j : Index N) (a : i.1 = j.1) :
    ∃ k : ℤ, add i k = j := by
  refine ⟨(j.2-i.2).val,Prod.ext a ?_⟩
  simp [add]

theorem loc_injective : Function.Injective (loc (N := N)) := by
  intro i j e
  have m (i : Index N) : (i.2.val : ℝ)*width N ∈ Ico (0:ℝ) (0+2) := by
    rw [zero_add]
    refine ⟨mul_nonneg (by positivity) (width_pos N).le,?_⟩
    exact (mul_lt_mul_of_pos_right (show (i.2.val:ℝ) < N by exact_mod_cast i.2.val_lt) (width_pos N)).trans_eq (width_mul N)
  have w := (AddCircle.coe_eq_coe_iff_of_mem_Ico (m i) (m j)).mp (congrArg Prod.snd e)
  have u : (i.2.val : ℝ) = j.2.val := mul_right_cancel₀ (width_pos N).ne' w
  exact Prod.ext (congrArg (@Prod.fst Bool Angle) e) (ZMod.val_injective _ (by exact_mod_cast u))

theorem shift_twice (z) (u v) : shift (shift z u) v = shift z (u+v) := by
  simp [shift,phase,add_assoc]

theorem mesh_exists (N : ℕ) [NeZero N] (z : Source) :
    ∃ (i : Index N) (t : ℝ), t ∈ Ico 0 (width N) ∧ shift (loc i) t = z := by
  let y : ℝ := ((AddCircle.equivIco (2:ℝ) 0) z.2).val
  let k := ⌊y/width N⌋
  have t := (le_div_iff₀ (width_pos N)).mp (Int.floor_le (y/width N))
  have p := (div_lt_iff₀ (width_pos N)).mp (Int.lt_floor_add_one (y/width N))
  refine ⟨(z.1,k),y-k*width N,⟨sub_nonneg.mpr t,by unfold k;linarith⟩,?_⟩
  rw [loc_eq _ k rfl]
  refine Prod.ext rfl ?_
  change phase _ + phase _ = z.2
  rw [phase,phase,← AddCircle.coe_add,add_sub_cancel]
  exact AddCircle.coe_equivIco

theorem loc_arc (p : loc j ∈ arc (loc i) s) :
    ∃ k : ℤ, (k:ℝ) * width N ∈ Icc (-s) s ∧ add i k = j := by
  obtain ⟨v,t,w⟩ := p
  obtain ⟨k,rfl⟩ := index_sub i j (congrArg (@Prod.fst Bool Angle) w)
  rw [loc_add] at w
  obtain ⟨l,q⟩ := phase_iff.mp (add_left_cancel (congrArg Prod.snd w))
  refine ⟨k+N*l,?_,by simp [add]⟩
  convert t using 2
  push_cast
  linear_combination (l:ℝ) * width_mul N - q

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
