import ArborescentTopology.GridRoute

/-!
# Separation of the horizontal and vertical pieces in three-space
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

def firstHalf (t : I) := 2*(t:ℝ) ≤ 1

def lastHalf (t : I) := 1 ≤ 2*(t:ℝ)

theorem split_halves (t : I) : firstHalf t ∨ lastHalf t := le_total _ _

theorem col_first (a : firstHalf t) (P : Index N → Space) (i) :
    column P i t = (P i).1.2 := by rw [column,max_eq_right (sub_nonpos.mpr a),along_zero]

theorem row_last (a : lastHalf t) (P : Index N → Space) (i) :
    row P i t = (P (succ i)).1.1 := by rw [row,min_eq_right a,along_one]

theorem first_inj (v : 1 < N) (p : Generic P) (a : firstHalf t) (b : firstHalf u)
    (w : row P i t = row P i u) : t = u := by
  rw [row,row,min_eq_left a,min_eq_left b] at w
  exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (along_inj (p (succ_ne v i).symm).1 w))

theorem last_inj (v : 1 < N) (p : Generic P) (a : lastHalf t) (b : lastHalf u)
    (w : column P i t = column P i u) : t = u := by
  rw [column,column,max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr b)] at w
  exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (sub_left_inj.mp (along_inj (p (succ_ne v i).symm).2.1 w)))

theorem first_end (v : 1 < N) (p : Generic P) (a : firstHalf t)
    (w : row P i t = (P (succ i)).1.1) : 2*(t:ℝ) = 1 := by
  rw [row,min_eq_left a] at w
  exact along_inj (p (succ_ne v i).symm).1 (w.trans (along_one ..).symm)

theorem last_start (v : 1 < N) (p : Generic P) (a : lastHalf t)
    (w : column P i t = (P i).1.2) : 2*(t:ℝ) = 1 := by
  rw [column,max_eq_left (sub_nonneg.mpr a)] at w
  exact sub_eq_zero.mp (along_inj (p (succ_ne v i).symm).2.1 (w.trans (along_zero ..).symm))

theorem meet_legs (v : 1 < N) (p : Generic P) (w : Spacing P d)
    (a : firstHalf t) (b : lastHalf u) (e : route P d i t = route P d j u) :
    (i = j ∧ t = u) ∨ (i = succ j ∧ t = 0 ∧ u = 1) := by
  have x : row P i t = row P j u := congrArg (fun z : Space => z.1.1) e
  have y : column P j u = column P i t := congrArg (fun z : Space => z.1.2) e.symm
  rw [row_last b] at x
  rw [col_first a] at y
  by_cases f : i = j
  · subst j
    exact .inl ⟨rfl,Subtype.ext (by linarith [first_end v p a x,last_start v p b y])⟩
  have z : depth P d i (row P i t) = depth P d j (row P j u) := congrArg Prod.snd e
  rw [x,row_last b,depth_last,depth_before w (succ_injective.ne (Ne.symm f))] at z
  have q : i = succ j := by by_contra g;exact (p g).2.2 z
  refine .inr ⟨q,?_,?_⟩
  · rw [← q] at x
    exact first_inj v p a (by unfold firstHalf;norm_num)
      (x.trans (show row P i 0 = (P i).1.1 by simp [row,along_zero]).symm)
  rw [q] at y
  exact last_inj v p b (by unfold lastHalf;norm_num)
    (y.trans (show column P j 1 = (P (succ j)).1.2 by norm_num [column,along_one]).symm)

theorem route_inj (v : 1 < N) (p : Generic P) (w : Spacing P d)
    (e : route P d i t = route P d j u) :
    (i = j ∧ t = u) ∨ (i = succ j ∧ t = 0 ∧ u = 1) ∨ (j = succ i ∧ u = 0 ∧ t = 1) := by
  have x : row P i t = row P j u := congrArg (fun z : Space => z.1.1) e
  have y : column P i t = column P j u := congrArg (fun z : Space => z.1.2) e
  rcases split_halves t with a|a <;> rcases split_halves u with b|b
  · rw [col_first a,col_first b] at y
    have q : i = j := by by_contra g;exact (p g).2.1 y
    subst j
    exact .inl ⟨rfl,first_inj v p a b x⟩
  · exact (meet_legs v p w a b e).imp_right Or.inl
  · rcases meet_legs v p w b a e.symm with ⟨r,s⟩|r
    · exact .inl ⟨r.symm,s.symm⟩
    exact .inr (.inr r)
  rw [row_last a,row_last b] at x
  have q : i = j := by by_contra g;exact (p (succ_injective.ne g)).1 x
  subst j
  exact .inl ⟨rfl,last_inj v p a b y⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
