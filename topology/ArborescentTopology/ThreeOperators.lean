import ArborescentTopology.TwoCrossings

/-!
# The braid relation on arbitrary functions of three colours
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable [Fintype α]

abbrev Triple (α : Type) := α → α → α → ℝ

def left (x : ℝ) (F : Triple α) : Triple α := fun a b c =>
  x * F a b c - x^2 * (same a b * ∑ i, F i i c)

def right (x : ℝ) (F : Triple α) : Triple α := fun a b c =>
  x * F a b c - x^2 * (same b c * ∑ i, F a i i)

theorem reduction (x : ℝ) (F : Triple α) (c : α) :
    ∑ i, right x (left x F) i i c = (x - x^2 * (Fintype.card α:ℝ)) * x * (∑ i, F i i c)
      - x^3 * (∑ i, F c i i) + x^4 * (∑ i, F i i c) := by
  simp only [right,left,same_self,one_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,contract,same_symm _ c,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem Palette.simple (h : Palette x α) (F : Triple α) (c : α) :
    ∑ i, right x (left x F) i i c = -x^3 * (∑ i, F c i i) := by
  rw [reduction,← h.size,delta]
  have z := h.ne
  field_simp
  ring

theorem Palette.reduced (h : Palette x α) (F : Triple α) (a b c : α) :
    left x (right x (left x F)) a b c =
      x^3*F a b c - x^4*(same a b*(∑ i, F i i c) + same b c*(∑ i, F a i i))
        + x^5*(same a b*(∑ i, F c i i) + same b c*(∑ i, F i i a)) := by
  rw [left,h.simple]
  simp only [right,left,Finset.sum_sub_distrib,← Finset.mul_sum,contract]
  ring

def backwards (F : Triple α) : Triple α := fun a b c => F c b a

theorem reverse_left (F : Triple α) :
    left x (backwards F) = backwards (right x F) := by
  funext a b c
  simp only [backwards,left,right,same_symm a b]

theorem reverse_right (F : Triple α) :
    right x (backwards F) = backwards (left x F) := by
  funext a b c
  simp only [backwards,left,right,same_symm b c]

theorem Palette.braid (h : Palette x α) (F : Triple α) :
    left x (right x (left x F)) = right x (left x (right x F)) := by
  funext a b c
  have t := h.reduced (backwards F) c b a
  rw [reverse_left,reverse_right,reverse_left] at t
  simp only [backwards,same_symm c b,same_symm b a] at t
  rw [h.reduced,t]
  ring

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
