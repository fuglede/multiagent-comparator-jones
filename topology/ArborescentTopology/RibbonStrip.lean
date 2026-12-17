import ArborescentTopology.AmbientQuotient

/-!
# Contracting one row or column of a doubled crossing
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

abbrev Pair (α : Type) := α × α

def cup (a : Pair α) := same a.1 a.2

theorem cup_square (a : Pair α) : cup a * cup a = cup a := by
  simp only [cup,same]
  split <;> simp

variable [Fintype α]

theorem cup_eval (F : Pair α → ℝ) : ∑ a, cup a * F a = ∑ i, F (i,i) := by
  simp [Fintype.sum_prod_type,cup,same]

theorem cup_close : ∑ a : Pair α, cup a * cup a = (Fintype.card α:ℝ) := by
  rw [cup_eval]
  simp [cup,same_self]

omit [Fintype α] in
theorem equal_pairs (a b : Pair α) : same a.1 b.1 * same a.2 b.2 = same a b := by
  rw [← same_pair]
  simp [same,Prod.ext_iff]

theorem invert_boxes (h : Palette x α) (s) (a b c d : α) :
    ∑ i, ∑ j, box x s a b i j * box x (!s) i j c d = same a c * same b d := by
  simp only [box_eq,parameter_flip]
  exact (h.par s).bigon _ _ _ _

theorem horizontal (h : Palette x α) (s j : Bool) (b d : α) (m : Pair α) :
    ∑ a, ∑ v, directed x s false j a b m.1 v * directed x s true j a v m.2 d =
      cup m * same b d := by
  cases j
  · have t := h.two (!s) true false m.1 b m.2 d
    simpa [directed,endAt,cup] using t
  have t := invert_boxes h s m.2 d m.1 b
  simp_rw [mul_comm (directed x s false true _ _ _ _)]
  rw [cup,same_symm m.1 m.2,same_symm b d]
  simpa [directed,endAt] using t

theorem vertical (h : Palette x α) (s i : Bool) (a c : α) (n : Pair α) :
    ∑ u, ∑ b, directed x s i true a b u n.2 * directed x s i false u b c n.1 =
      same a c * cup n := by
  cases i
  · have t := invert_boxes h (!s) a n.2 c n.1
    simp only [Bool.not_not] at t
    rw [cup,same_symm n.1 n.2]
    simpa [directed,endAt] using t
  have t := h.two (!s) true false a n.2 c n.1
  rw [cup,same_symm n.1 n.2]
  simpa [directed,endAt] using t

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
