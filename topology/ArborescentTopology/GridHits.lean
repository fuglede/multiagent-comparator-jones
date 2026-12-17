import ArborescentTopology.GridApproximation

/-!
# Incidence and positions of projected crossings in a rectangular route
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

def withinLeg (x y z : ℝ) := x < z ∧ z < y ∨ y < z ∧ z < x

def Hit (P : Index N → Space) (i j : Index N) :=
  withinLeg (P i).1.1 (P (succ i)).1.1 (P j).1.1 ∧
  withinLeg (P (pred j)).1.2 (P j).1.2 (P i).1.2

def point (P : Index N → Space) (i j : Index N) : Plane := ((P j).1.1,(P i).1.2)

variable {x y z : ℝ}

theorem withinLeg.bounds (w : withinLeg x y z) : x ≠ z ∧ y ≠ z ∧ x ≠ y := by
  rcases w with ⟨a,b⟩|⟨a,b⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem withinLeg.position (w : withinLeg x y z) : ∃ t ∈ Ioo (0:ℝ) 1, along x y t = z := by
  have n := sub_ne_zero.mpr w.bounds.2.2.symm
  refine ⟨(z-x)/(y-x),?_,by rw [along,div_mul_cancel₀ _ n];ring⟩
  rcases w with ⟨a,b⟩|⟨a,b⟩
  · have g := sub_pos.mpr (a.trans b)
    exact ⟨div_pos (sub_pos.mpr a) g,(div_lt_iff₀ g).mpr (by linarith)⟩
  have g : y-x < 0 := sub_neg.mpr (a.trans b)
  exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr b) g,(div_lt_iff_of_neg g).mpr (by linarith)⟩

theorem leg_of_box (w : z ∈ uIcc x y) (a : x ≠ z) (b : y ≠ z) : withinLeg x y z := by
  rcases mem_uIcc.mp w with ⟨t,r⟩|⟨t,r⟩
  · exact .inl ⟨t.lt_of_ne a,r.lt_of_ne b.symm⟩
  exact .inr ⟨t.lt_of_ne b,r.lt_of_ne a.symm⟩

theorem Hit.indices (h : Hit P i j) : i ≠ j ∧ succ i ≠ j ∧ i ≠ pred j :=
  ⟨fun e => h.1.bounds.1 (by rw [e]),fun e => h.1.bounds.2.1 (by rw [e]),
    fun e => h.2.bounds.1 (by rw [e])⟩

theorem Hit.horizontal (h : Hit P i j) (w : Spacing P d) :
    ∃ t : I, 0 < (t:ℝ) ∧ 2*(t:ℝ) < 1 ∧ route P d i t = (point P i j,(P i).2) := by
  obtain ⟨a,⟨b,c⟩,q⟩ := h.1.position
  let t : I := ⟨a/2,by constructor <;> linarith⟩
  have k : 2*(t:ℝ) = a := by dsimp [t];ring
  have u : firstHalf t := k.trans_le c.le
  have v : row P i t = (P j).1.1 := by rw [row,min_eq_left u,k,q]
  refine ⟨t,by linarith,k.trans_lt c,?_⟩
  rw [route,v,col_first u,depth_before w h.indices.2.1.symm]
  rfl

theorem Hit.vertical (h : Hit P i j) (d : ℝ) :
    ∃ t : I, 1 < 2*(t:ℝ) ∧ (t:ℝ) < 1 ∧ route P d (pred j) t = (point P i j,(P j).2) := by
  obtain ⟨a,⟨b,c⟩,q⟩ := h.2.position
  let t : I := ⟨(a+1)/2,by constructor <;> linarith⟩
  have k : 2*(t:ℝ)-1 = a := by dsimp [t];ring
  have u : lastHalf t := by unfold lastHalf;linarith
  have v : column P (pred j) t = (P i).1.2 := by
    rw [column,max_eq_left (sub_nonneg.mpr u),k,succ_pred,q]
  refine ⟨t,by linarith,by linarith,?_⟩
  rw [route,v,row_last u,depth_last,succ_pred]
  rfl

theorem point_injective (h : Generic P) :
    Function.Injective (Function.uncurry (point P)) := by
  rintro ⟨a,b⟩ ⟨c,l⟩ e
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  exact Prod.ext (by by_contra v;exact (h v).2.1 y) (by by_contra v;exact (h v).1 x)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
