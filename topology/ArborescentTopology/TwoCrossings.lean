import ArborescentTopology.CrossingTensor

/-!
# The second Reidemeister move and reversal of the two strand directions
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

theorem trace_equal (x : ℝ) (d e : α) :
    ∑ i, cross x i i d e = (x - (Fintype.card α:ℝ) * x^2) * same d e := by
  have t (i) : same i e * same i d = same d i * same i e := by
    rw [same_symm d i,mul_comm]
  simp only [cross,same_self,one_mul,t,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,trace_pair]
  ring

theorem Palette.bigon (h : Palette x α) (a b d e : α) :
    ∑ u, ∑ v, cross x a b u v * cross x⁻¹ u v d e = same a d * same b e := by
  rw [apply_cross x a b (fun v u => cross x⁻¹ u v d e),trace_equal,← h.size,delta,cross,same_symm b a]
  have z := h.ne
  field_simp
  ring

def endAt (u : Bool) (a b : α) := if u then b else a

def directed (x : ℝ) (s i j : Bool) (a b u v : α) :=
  box x ((s ^^ i) ^^ j) (endAt i a u) (endAt j b v) (endAt i u a) (endAt j v b)

def scalar (x : ℝ) (i j : Bool) := if i = j then 1 else -(x⁻¹^3)

omit [Fintype α] in
theorem directed_eq (k : x ≠ 0) (s i j : Bool) (a b u v : α) :
    directed x s i j a b u v =
      scalar (parameter x s) i j * cross (parameter x s) a b u v := by
  have t : parameter x s ≠ 0 := by cases s <;> simp [parameter,k]
  rw [directed,box_eq]
  cases i <;> cases j <;> simp [endAt,scalar,parameter_flip,cross,same_symm u b,
    same_symm v a,same_symm u v,same_symm b a] <;> field_simp <;> ring

theorem scalar_inv (k : x ≠ 0) (i j) : scalar x i j * scalar x⁻¹ i j = 1 := by
  unfold scalar
  split
  · exact one_mul _
  rw [neg_mul_neg,inv_inv,← mul_pow,inv_mul_cancel₀ k,one_pow]

theorem Palette.two (h : Palette x α) (s i j : Bool) (a b d e : α) :
    ∑ u, ∑ v, directed x s i j a b u v * directed x (!s) i j u v d e =
      same a d * same b e := by
  have t (u v) :
      directed x s i j a b u v * directed x (!s) i j u v d e =
        cross (parameter x s) a b u v * cross (parameter x s)⁻¹ u v d e := by
    rw [directed_eq h.ne,directed_eq h.ne,parameter_flip,mul_mul_mul_comm,
      scalar_inv (h.par s).ne,one_mul]
  simp only [t]
  exact (h.par s).bigon _ _ _ _

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
