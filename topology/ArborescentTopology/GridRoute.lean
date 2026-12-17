import ArborescentTopology.GridPaths

/-!
# A continuous rectangular route with depth changes away from crossings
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

def succ (i : Index N) := add i 1

def pred (i : Index N) := add i (-1)

theorem pred_succ (i : Index N) : pred (succ i) = i := by
  rw [pred,succ,index_add]
  simpa using index_zero i

theorem succ_pred (i : Index N) : succ (pred i) = i := by
  rw [pred,succ,index_add]
  simpa using index_zero i

theorem succ_injective : Function.Injective (succ (N:=N)) := Function.LeftInverse.injective pred_succ

theorem succ_ne (a : 1 < N) (i : Index N) : succ i ≠ i := by
  have : Fact (1 < N) := ⟨a⟩
  intro t
  have c : i.2 + 1 = i.2 := by simpa [add,succ] using congrArg Prod.snd t
  have k : (1:ZMod N) = 0 := add_left_cancel (c.trans (add_zero _).symm)
  exact one_ne_zero k

def Spacing (P : Index N → Space) (d : ℝ) :=
  0 < d ∧ ∀ i j, i ≠ j → d < |(P i).1.1 - (P j).1.1|

theorem Generic.spacing [NeZero N] (h : Generic P) : ∃ d, Spacing P d := by
  have k : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → d < |(P i).1.1 - (P j).1.1| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases v : i = j
    · exact Eventually.of_forall fun _ w => (w v).elim
    have e : Iio |(P i).1.1 - (P j).1.1| ∈ 𝓝[>] (0:ℝ) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (h v).1)))
    exact (eventually_mem_set.mpr e).mono fun _ q _ => q
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and k).exists

def along (x y v : ℝ) := x + v * (y-x)

theorem along_zero (x y) : along x y 0 = x := by simp [along]

theorem along_one (x y) : along x y 1 = y := by simp [along]

theorem along_inj {x y : ℝ} (p : x ≠ y) : Function.Injective (along x y) :=
  fun _ _ h => mul_right_cancel₀ (sub_ne_zero.mpr p.symm) (add_left_cancel h)

theorem along_box (x y : ℝ) {v : ℝ} (p : v ∈ I) : along x y v ∈ uIcc x y := by
  rcases le_total x y with q|q
  · apply mem_uIcc_of_le <;> unfold along <;> nlinarith [p.1,p.2]
  apply mem_uIcc_of_ge <;> unfold along <;> nlinarith [p.1,p.2]

def row (P : Index N → Space) (i : Index N) (t : I) :=
  along (P i).1.1 (P (succ i)).1.1 (min (2*t) 1)

def column (P : Index N → Space) (i : Index N) (t : I) :=
  along (P i).1.2 (P (succ i)).1.2 (max (2*t-1) 0)

def depth (P : Index N → Space) (d : ℝ) (i : Index N) (x : ℝ) :=
  along (P i).2 (P (succ i)).2 (max (1 - |x - (P (succ i)).1.1|/d) 0)

def route (P : Index N → Space) (d : ℝ) (i : Index N) (t : I) : Space :=
  ((row P i t,column P i t),depth P d i (row P i t))

theorem route_continuous (P : Index N → Space) (d : ℝ) (i : Index N) :
    Continuous (route P d i) := by
  unfold route row column depth along
  fun_prop

theorem depth_last (P : Index N → Space) (d : ℝ) (i : Index N) :
    depth P d i (P (succ i)).1.1 = (P (succ i)).2 := by
  simp [depth,along_one]

theorem depth_before (w : Spacing P d) (k : j ≠ succ i) :
    depth P d i (P j).1.1 = (P i).2 := by
  have m := (lt_div_iff₀ w.1).mpr (show 1*d < _ by simpa using w.2 _ _ k)
  rw [depth,max_eq_right (sub_nonpos.mpr m.le),along_zero]

theorem route_zero (a : 1 < N) (w : Spacing P d) (i : Index N) : route P d i 0 = P i := by
  simp [route,row,column,along_zero,depth_before w (succ_ne a i).symm]

theorem route_one (P : Index N → Space) (d : ℝ) (i : Index N) : route P d i 1 = P (succ i) := by
  norm_num [route,row,column,along_one,depth_last]

theorem route_box (w : Spacing P d) (i : Index N) (t) :
    route P d i t ∈ uIcc (P i) (P (succ i)) := by
  have a : row P i t ∈ uIcc (P i).1.1 (P (succ i)).1.1 :=
    along_box _ _ ⟨le_min (by linarith [t.prop.1]) zero_le_one,min_le_right ..⟩
  have b : column P i t ∈ uIcc (P i).1.2 (P (succ i)).1.2 :=
    along_box _ _ ⟨le_max_right ..,max_le (by linarith [t.prop.2]) zero_le_one⟩
  have c : depth P d i (row P i t) ∈ uIcc (P i).2 (P (succ i)).2 :=
    along_box _ _ ⟨le_max_right ..,max_le
      (sub_le_self _ (div_nonneg (abs_nonneg _) w.1.le)) zero_le_one⟩
  exact ⟨⟨⟨a.1,b.1⟩,c.1⟩,⟨⟨a.2,b.2⟩,c.2⟩⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
