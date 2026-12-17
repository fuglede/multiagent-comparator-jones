import ArborescentTopology.GridIntersection

/-!
# A quotient of closed intervals spelling out the two source circles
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

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

def piece (i : Index N) (t : I) := shift (loc i) ((t:ℝ) * width N)

theorem piece_zero (i : Index N) : piece i 0 = loc i := by simp [piece,shift_zero]

theorem piece_one [NeZero N] (i : Index N) : piece i 1 = loc (succ i) := by
  simp [piece,succ,loc_add]

theorem piece_continuous (i : Index N) : Continuous (piece i) :=
  shift_continuous.comp (continuous_const.prodMk (continuous_subtype_val.mul continuous_const))

theorem piece_surjective (N) [NeZero N] (z : Source) : ∃ i : Index N, ∃ t, piece i t = z := by
  obtain ⟨i,u,v,rfl⟩ := mesh_exists N z
  exact ⟨i,⟨_,div_mem v.1 (width_pos N).le v.2.le⟩,by
    simp [piece,div_mul_cancel₀ _ (width_pos N).ne']⟩

theorem piece_shift [NeZero N] (e : piece i t = piece j u) :
    ∃ k : ℤ, add i k = j ∧ (t:ℝ) - u = k := by
  obtain ⟨k,rfl⟩ := index_sub i j (congrArg (@Prod.fst Bool Angle) e)
  rw [piece,piece,loc_add,shift_twice] at e
  obtain ⟨l,q⟩ := phase_iff.mp (add_left_cancel (congrArg Prod.snd e))
  refine ⟨k+N*l,by simp [add],?_⟩
  apply mul_right_cancel₀ (width_pos N).ne'
  push_cast
  linear_combination q - (l:ℝ)*width_mul N

theorem piece_inj [NeZero N] (e : piece i t = piece j u) :
    (i = j ∧ t = u) ∨ (i = succ j ∧ t = 0 ∧ u = 1) ∨ (j = succ i ∧ u = 0 ∧ t = 1) := by
  obtain ⟨k,v,q⟩ := piece_shift e
  have a : -1 ≤ k := by exact_mod_cast (show -(1:ℝ) ≤ k by linarith [t.prop.1,u.prop.2])
  have b : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith [u.prop.1,t.prop.2])
  interval_cases k
  · rw [← v]
    norm_num at q
    exact .inr (.inl ⟨(succ_pred i).symm,Icc.coe_eq_zero.mp (by linarith [t.prop.1,u.prop.2]),
      Icc.coe_eq_one.mp (by linarith [t.prop.1,u.prop.2])⟩)
  · rw [index_zero] at v
    exact .inl ⟨v,Subtype.ext (sub_eq_zero.mp (q.trans (Int.cast_zero)))⟩
  norm_num at q
  exact .inr (.inr ⟨v.symm,Icc.coe_eq_zero.mp (by linarith [t.prop.2,u.prop.1]),
    Icc.coe_eq_one.mp (by linarith [t.prop.2,u.prop.1])⟩)

theorem piece_map [NeZero N] (v : 1 < N) (w : Spacing P d)
    (e : piece i t = piece j u) : route P d i t = route P d j u := by
  rcases piece_inj e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · rw [route_zero v w,route_one]
  rw [route_zero v w,route_one]

theorem route_map [NeZero N] (v : 1 < N) (p : Generic P) (w : Spacing P d)
    (e : route P d i t = route P d j u) : piece i t = piece j u := by
  rcases route_inj v p w e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · rw [piece_zero,piece_one]
  rw [piece_zero,piece_one]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
