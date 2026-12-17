import ArborescentTopology.RibbonStrip

/-!
# The two cap identities of the four-crossing block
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

variable [Fintype α]

def row (x : ℝ) (s j : Bool) (a c : Pair α) (b d : α) : ℝ :=
  ∑ v, directed x s false j a.1 b c.1 v * directed x s true j a.2 v c.2 d

def col (x : ℝ) (s i : Bool) (b d : Pair α) (a c : α) : ℝ :=
  ∑ u, directed x s i true a b.2 u d.2 * directed x s i false u b.1 c d.1

theorem row_slide (h : Palette x α) (s j : Bool) (c : Pair α) (b d : α) :
    ∑ a, cup a * row x s j a c b d = cup c * same b d := by
  rw [cup_eval]
  exact horizontal h s j b d c

theorem col_slide (h : Palette x α) (s i : Bool) (d : Pair α) (a c : α) :
    ∑ b, cup b * col x s i b d a c = same a c * cup d := by
  rw [cup_eval]
  simp only [col]
  rw [Finset.sum_comm]
  exact vertical h s i a c d

abbrev Block (α : Type) := Pair α → Pair α → Pair α → Pair α → ℝ

def doubled (x : ℝ) (s : Bool) (a b c d : Pair α) : ℝ :=
  ∑ m : Pair α, row x s true a m b.2 d.2 * row x s false m c b.1 d.1

theorem doubled_columns (x : ℝ) (s : Bool) (a b c d : Pair α) :
    doubled x s a b c d = ∑ n : Pair α, col x s false b n a.1 c.1 * col x s true n d a.2 c.2 := by
  simp only [doubled,row,col,Finset.sum_mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  conv_rhs => enter [2,i,2,j]; rw [← Fintype.sum_prod_type (fun m : Pair α =>
    directed x s false true a.1 b.2 m.1 j * directed x s false false m.1 b.1 c.1 i *
      (directed x s true true a.2 j m.2 d.2 * directed x s true false m.2 i c.2 d.1))]
  conv_rhs => enter [2,i];rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2,i];rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  exact mul_mul_mul_comm ..

structure Sliding (Q : Block α) : Prop where
  left : ∀ b c d, ∑ a, cup a * Q a b c d = cup c * same b d
  right : ∀ a c d, ∑ b, cup b * Q a b c d = same a c * cup d

theorem doubled_slides (h : Palette x α) (s) : Sliding (α:=α) (doubled x s) := by
  constructor
  · intro b c d
    simp only [doubled,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,row_slide h]
    simp_rw [mul_right_comm _ (same b.2 d.2)]
    rw [← Finset.sum_mul,row_slide h,mul_assoc,equal_pairs]
  intro a c d
  simp only [doubled_columns,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,col_slide h]
  simp only [mul_assoc,← Finset.mul_sum]
  rw [col_slide h,← mul_assoc,equal_pairs]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
