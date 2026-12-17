import ArborescentTopology.ThreeOperators

/-!
# The third Reidemeister move with six fixed external colours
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

def basis (f e d : α) : Triple α := fun a b c => same f a * same e b * same d c

theorem basis_left (x : ℝ) (f e d a b c : α) :
    left x (basis f e d) a b c = cross x a b e f * same d c := by
  have t : ∑ i, same f i * same e i = same e f := contract f (same e)
  rw [left]
  simp only [basis,← Finset.sum_mul,t,cross,same_symm f a,same_symm e b]
  ring

theorem basis_right (x : ℝ) (f e d a b c : α) :
    right x (basis f e d) a b c = cross x b c d e * same f a := by
  have t : ∑ i, same e i * same d i = same d e := contract e (same d)
  simp only [basis,right,mul_assoc,← Finset.mul_sum,t,cross,same_symm e b,same_symm d c]
  ring

theorem double_left (x : ℝ) (f e d a b c : α) :
    right x (left x (basis f e d)) a b c =
      ∑ w, cross x b c d w * cross x a w e f := by
  rw [right,← apply_cross x b c (fun y z => left x (basis f e d) a y z),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [basis_left,same,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]

theorem double_right (x : ℝ) (f e d a b c : α) :
    left x (right x (basis f e d)) a b c =
      ∑ u, cross x a b u f * cross x u c d e := by
  rw [left,← apply_cross x a b (fun y z => right x (basis f e d) y z c)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [basis_right,same,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]

theorem Palette.triangle (h : Palette x α) (a b c d e f : α) :
    (∑ u, ∑ v, ∑ w, cross x a b u v * (cross x u c d w * cross x v w e f)) =
      ∑ v, ∑ w, ∑ u, cross x b c v w * (cross x a w u f * cross x u v d e) := by
  have g : left x (right x (left x (basis f e d))) a b c =
      right x (left x (right x (basis f e d))) a b c := by rw [h.braid]
  conv_lhs at g => rw [left]
  conv_rhs at g => rw [right]
  rw [
    ← apply_cross x a b (fun y z => right x (left x (basis f e d)) y z c),
    ← apply_cross x b c (fun y z => left x (right x (basis f e d)) a y z)] at g
  simpa only [double_left,double_right,Finset.mul_sum] using g

theorem Palette.three (h : Palette x α) (s i j k : Bool) (a b c d e f : α) :
    (∑ u, ∑ v, ∑ w, directed x s i j a b u v *
      (directed x s i k u c d w * directed x s j k v w e f)) =
      ∑ v, ∑ w, ∑ u, directed x s j k b c v w *
        (directed x s i k a w u f * directed x s i j u v d e) := by
  have q (z t r x y w : ℝ) : (z*x)*((t*y)*(r*w)) = (z*t*r)*(x*(y*w)) := by ring
  simp only [directed_eq h.ne,q (scalar _ _ _) (scalar _ _ _) (scalar _ _ _),
    ← Finset.mul_sum]
  have t := (h.par s).triangle a b c d e f
  simp only [← Finset.mul_sum] at t
  rw [t]
  ring

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
