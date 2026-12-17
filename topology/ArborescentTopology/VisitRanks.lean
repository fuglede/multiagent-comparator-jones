import ArborescentTopology.GaussNames

/-!
# A comparison of two visits using only edge indices and coordinate order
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

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

def arcIndex (a : Cross P S × Bool) :=
  if a.2 then pred a.1.val.2 else a.1.val.1

def moment (a : Cross P S × Bool) :=
  if a.2 then late a.1.prop.2.2.2 else early a.1.prop.2.2.1

def rank (a : Cross P S × Bool) := ((arcIndex a).2.val + (moment a:ℝ)) * width N

theorem visit_piece (a : Cross P S × Bool) : visit a = piece (arcIndex a) (moment a) := by
  rcases a with ⟨_,_|_⟩ <;> rfl

theorem moment_pos (a : Cross P S × Bool) : (moment a:ℝ) ∈ Ioo (0:ℝ) 1 := by
  rcases a with ⟨h,_|_⟩
  · have t := early_spec h.prop.2.2.1
    exact ⟨t.1,by change (early _:ℝ) < 1;linarith [t.2.1]⟩
  have t := late_spec h.prop.2.2.2
  exact ⟨by change 0 < (late _:ℝ);linarith [t.1],t.2.1⟩

theorem rank_valid [NeZero N] (a : Cross P S × Bool) :
    rank a ∈ Ico 0 2 ∧ phase (rank a) = (visit a).2 := by
  constructor
  · have h : ((arcIndex a).2.val : ℝ) + 1 ≤ N := by
      exact_mod_cast (show (arcIndex a).2.val + 1 ≤ N from (arcIndex a).2.val_lt)
    exact ⟨mul_nonneg (add_nonneg (by positivity) (moment_pos a).1.le) (width_pos N).le,
      (mul_lt_mul_of_pos_right (show ((arcIndex a).2.val : ℝ) + moment a < N by
        linarith [(moment_pos a).2]) (width_pos N)).trans_eq (width_mul N)⟩
  rw [visit_piece]
  simp [rank,piece,shift,loc,phase,add_mul]

theorem rank_lt [NeZero N] (a b : Cross P S × Bool) (k : (visit a).1 = (visit b).1) :
    rank a < rank b ↔ (arcIndex a).2.val < (arcIndex b).2.val ∨
      arcIndex a = arcIndex b ∧ moment a < moment b := by
  rw [visit_piece,visit_piece] at k
  change (arcIndex a).1 = (arcIndex b).1 at k
  rw [rank,rank,mul_lt_mul_iff_left₀ (width_pos N)]
  by_cases e : arcIndex a = arcIndex b
  · rw [e]
    simp
  have m : (arcIndex a).2.val ≠ (arcIndex b).2.val :=
    fun h => e (Prod.ext k (ZMod.val_injective _ h))
  have g (a b : Cross P S × Bool) (h : (arcIndex a).2.val < (arcIndex b).2.val) :
      ((arcIndex a).2.val:ℝ) + moment a < ((arcIndex b).2.val:ℝ) + moment b := by
    have d : ((arcIndex a).2.val:ℝ)+1 ≤ (arcIndex b).2.val := by
      exact_mod_cast (show (arcIndex a).2.val+1 ≤ _ from h)
    linarith [(moment_pos a).2,(moment_pos b).1]
  rcases m.lt_or_gt with t|t
  · exact iff_of_true (g _ _ t) (.inl t)
  exact iff_of_false (not_lt.mpr (g _ _ t).le) (by simp [e,not_lt.mpr t.le])

theorem legTime_lt {x y a b : ℝ} (p : withinLeg x y a) (q : withinLeg x y b) :
    legTime p < legTime q ↔ if x < y then a < b else b < a := by
  have u := (legTime_spec p).2
  have v := (legTime_spec q).2
  unfold along at u v
  split
  · have k := sub_pos.mpr ‹x < y›
    constructor
    · intro w
      linarith [mul_lt_mul_of_pos_right w k]
    intro w
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h k.le]
  have k := sub_neg.mpr ((le_of_not_gt ‹¬ x < y›).lt_of_ne p.bounds.2.2.symm)
  constructor
  · intro w
    linarith [mul_lt_mul_of_neg_right w k]
  intro w
  by_contra! h
  linarith [mul_le_mul_of_nonpos_right h k.le]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
