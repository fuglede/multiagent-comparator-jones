import ArborescentTopology.Palette

/-!
# Two-strand contractions and the first Reidemeister move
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

def same (a b : α) : ℝ := if a = b then 1 else 0

theorem same_symm (a b : α) : same a b = same b a := by simp [same,eq_comm]

theorem same_self (a : α) : same a a = 1 := by simp [same]

theorem same_pair (a b u v : α) :
    (if a = b ∧ u = v then (1:ℝ) else 0) = same a b * same u v := by
  by_cases q : a = b <;> simp [same,q]

def cross (x : ℝ) (a b u v : α) :=
  x * (same a v * same b u) - x^2 * (same a b * same u v)

def parameter (x : ℝ) (s : Bool) := if s then x else x⁻¹

theorem box_eq (x : ℝ) (s : Bool) (a b u v : α) : box x s a b u v = cross (parameter x s) a b u v := by
  cases s <;> simp [box,joins,localWeight,same_pair,cross,parameter,sub_eq_add_neg]

theorem parameter_flip (x : ℝ) (s) : parameter x (!s) = (parameter x s)⁻¹ := by
  cases s <;> simp [parameter]

theorem swap (x : ℝ) (a b u v : α) : cross x b a v u = cross x a b u v := by
  rw [cross,cross,same_symm b a,same_symm v u]
  ring

variable [Fintype α]

theorem Palette.inv (h : Palette x α) : Palette x⁻¹ α :=
  ⟨inv_pos.mpr h.pos,by rw [← h.size,delta,delta,inv_inv,add_comm]⟩

theorem Palette.par (h : Palette x α) (s : Bool) : Palette (parameter x s) α := by
  cases s
  · exact h.inv
  exact h

theorem contract (a : α) (f : α → ℝ) : ∑ i, same a i * f i = f a := by simp [same]

theorem trace_pair (a b : α) : ∑ i, same a i * same i b = same a b :=
  contract a (fun i => same i b)

theorem Palette.curl (h : Palette x α) (a b : α) :
    ∑ i, cross x a i i b = same a b := by
  simp only [cross,same_self,mul_one,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,trace_pair,← h.size,delta]
  have z := h.ne
  field_simp
  ring

theorem Palette.curl_top (h : Palette x α) (s : Bool) (a b : α) :
    ∑ i, box x s a i i b = same a b := by
  simp only [box_eq]
  exact (h.par s).curl _ _

theorem Palette.curl_bottom (h : Palette x α) (s : Bool) (a b : α) :
    ∑ i, box x s i a b i = same a b := by
  simp only [box_eq,swap _ a]
  exact (h.par s).curl _ _

theorem apply_cross (x : ℝ) (a b : α) (f : α → α → ℝ) :
    (∑ u, ∑ v, cross x a b u v * f v u) =
      x * f a b - x^2 * (same a b * ∑ i, f i i) := by
  have t (u v) : cross x a b u v * f v u =
      x * (same b u * (same a v * f v u)) - x^2 * (same a b * (same u v * f v u)) := by
    unfold cross;ring
  simp only [t,Finset.sum_sub_distrib,← Finset.mul_sum,contract]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
