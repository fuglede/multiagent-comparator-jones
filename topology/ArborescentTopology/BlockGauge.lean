import ArborescentTopology.MeridionalAnnuli

/-!
# The cylinder as a radial ball with a straight diameter
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Patch
def EndPoint (s : I) := s = 0 ∨ s = 1

def Skin (z : Block) := SumBall.norm z.1.val = 1 ∨ EndPoint z.2
abbrev Shell := {z : Block // Skin z}

def axis (s : I) : Block := (central,s)

def boxSize (x : Space) := max (SumBall.norm x.1) (2 * |x.2|)

theorem box_cont : Continuous boxSize := by unfold boxSize SumBall.norm; fun_prop

theorem box_nonneg (x : Space) : 0 ≤ boxSize x :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem box_zero {x : Space} (h : boxSize x = 0) : x = 0 := by
  obtain ⟨a,b⟩ := max_le_iff.mp h.le
  exact Prod.ext (norm_zero (le_antisymm a (norm_nonneg _)))
    (abs_eq_zero.mp (by linarith [abs_nonneg x.2]))

theorem radius_nonzero {x : Space} (h : x ≠ 0) : 0 < radius x := by
  apply Real.sqrt_pos.mpr
  by_contra! e
  unfold squares at e
  have a := sq_nonneg x.1.1
  have b := sq_nonneg x.1.2
  have c := sq_nonneg x.2
  apply h
  exact Prod.ext (Prod.ext (sq_eq_zero_iff.mp (by linarith))
    (sq_eq_zero_iff.mp (by linarith))) (sq_eq_zero_iff.mp (by linarith))

theorem box_pos {x : Space} (e : x ≠ 0) : 0 < boxSize x :=
  lt_of_le_of_ne (box_nonneg _) fun h => e (box_zero h.symm)

theorem box_smul {r : ℝ} (k : 0 ≤ r) (x : Space) : boxSize (r • x) = r * boxSize x := by
  change boxSize (Ball.times r x) = _
  simp only [boxSize,Ball.times,SumBall.norm,abs_mul,abs_of_nonneg k,mul_max_of_nonneg _ _ k]
  congr 1 <;> ring

theorem radius_smul {r : ℝ} (k : 0 ≤ r) (x : Space) : radius (r • x) = r * radius x := by
  change radius (Ball.times r x) = _
  rw [radius,Ball.squares_times,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq k]
  rfl

theorem box_bound (z : Block) : boxSize (centerBox z) ≤ 1 := by
  refine max_le (norm_bounds z.1).2 ?_
  change 2 * |z.2.val-1/2| ≤ 1
  rw [abs_eq_max_neg]
  grind [z.2.prop.1,z.2.prop.2]

theorem box_skin (z : Block) : boxSize (centerBox z) = 1 ↔ Skin z := by
  have e := max_le_iff.mp (box_bound z)
  have t : 2 * |(centerBox z).2| = 1 ↔ EndPoint z.2 := by
    change 2 * |z.2.val-1/2| = 1 ↔ _
    simp only [abs_eq_max_neg,EndPoint,Subtype.ext_iff,show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl]
    grind
  unfold boxSize
  change _ ↔ SumBall.norm (centerBox z).1 = 1 ∨ _
  rw [max_eq_iff,← t]
  grind

theorem box_range {x : Space} (h : boxSize x ≤ 1) : ∃ z, centerBox z = x := by
  obtain ⟨a,b⟩ := max_le_iff.mp h
  let d : Diamond := ⟨x.1,by unfold SumBall.norm at a; linarith⟩
  let r : I := ⟨x.2+1/2,by constructor <;> linarith [le_abs_self x.2,neg_le_abs x.2]⟩
  exact ⟨(d,r),Prod.ext rfl (add_sub_cancel_right _ _)⟩

def expand (x : Space) := (radius x / boxSize x) • x
def shrink (x : Space) := (boxSize x / radius x) • x

theorem expand_size (x : Space) : boxSize (expand x) = radius x := by
  by_cases e : x = 0
  · simp [e,expand,boxSize,SumBall.norm,radius,squares]
  rw [expand,box_smul (div_nonneg (radius_nonzero e).le (box_nonneg x)),
    div_mul_cancel₀ _ (box_pos e).ne']

theorem shrink_radius (x : Space) : radius (shrink x) = boxSize x := by
  by_cases e : x = 0
  · simp [e,shrink,boxSize,SumBall.norm,radius,squares]
  rw [shrink,radius_smul (div_nonneg (box_nonneg x) (radius_nonzero e).le),
    div_mul_cancel₀ _ (radius_nonzero e).ne']

theorem expand_smul {r : ℝ} (k : 0 ≤ r) (x : Space) : expand (r • x) = r • expand x := by
  rcases k.eq_or_lt with h|h
  · simp [← h,expand]
  rw [expand,radius_smul k,box_smul k,mul_div_mul_left _ _ h.ne',expand,smul_comm]

theorem shrink_smul {r : ℝ} (k : 0 ≤ r) (x : Space) : shrink (r • x) = r • shrink x := by
  rcases k.eq_or_lt with h|h
  · simp [← h,shrink]
  rw [shrink,radius_smul k,box_smul k,mul_div_mul_left _ _ h.ne',shrink,smul_comm]

theorem inverse_expand (x : Space) : shrink (expand x) = x ∧ expand (shrink x) = x := by
  by_cases e : x = 0
  · simp [e,shrink,expand]
  have a := box_pos e
  have b := radius_nonzero e
  constructor
  · rw [expand,shrink_smul (div_nonneg b.le a.le),shrink,← mul_smul,
      div_mul_div_cancel₀ a.ne',div_self b.ne',one_smul]
  rw [shrink,expand_smul (div_nonneg a.le b.le),expand,← mul_smul,
    div_mul_div_cancel₀ b.ne',div_self a.ne',one_smul]

end Jones.Arborescent.Pillow.Geometry.Direct
