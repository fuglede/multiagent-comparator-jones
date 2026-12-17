import ArborescentTopology.FiniteGrid

/-!
# Extending a plane field with only finitely many zeros
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {S T : Set ℝ} {D E : Set Plane}

theorem match_sign (d : IsCompact D) (s : S.Finite) {f : Plane → ℝ} (a : Continuous f) :
    ∃ (g : Plane → ℝ) (T : Set ℝ), Continuous g ∧ T.Finite ∧ Disjoint S T ∧
      (∀ x ∈ D, 1/2 ≤ |f x| → 0 < f x * g x) ∧ ∀ x, g x = 0 → x.1 ∈ T ∨ x.2 ∈ T := by
  let A := D ∩ {x | 1/2 ≤ f x}
  let B := {x | f x ≤ -1/2}
  have c : IsCompact A := d.inter_right (isClosed_le continuous_const a)
  have e : IsClosed B := isClosed_le a continuous_const
  have v : Disjoint A B := Set.disjoint_left.mpr fun x h j =>
    not_le.mpr (show (-1:ℝ)/2 < 1/2 by norm_num) (le_trans h.2 j)
  obtain ⟨g,T,k,b,w,u,l,t⟩ := grid c e v s
  refine ⟨g,T,k,b,w,?_,t⟩
  intro x h z
  rcases le_abs.mp z with p|p
  · exact mul_pos (by linarith) (u x ⟨h,p⟩)
  exact mul_pos_of_neg_of_neg (by linarith) (l x (show f x ≤ -1/2 by linarith))

theorem blend_ne {x y t : ℝ} (a : 0 < x*y) (k : t ∈ Set.Icc (0:ℝ) 1) :
    t*x+(1-t)*y ≠ 0 := by
  have m : x ≠ 0 := left_ne_zero_of_mul a.ne'
  have l : 0 < t*x^2 + (1-t)*(x*y) := by
    rcases k.1.eq_or_lt with rfl|u
    · simpa using a
    exact add_pos_of_pos_of_nonneg (mul_pos u (sq_pos_of_ne_zero m))
      (mul_nonneg (sub_nonneg.mpr k.2) a.le)
  intro j
  apply l.ne'
  linear_combination x * j

theorem finite_zeros (d : IsCompact D) {f : Plane → Plane} (c : Continuous f)
    (u : ∀ x ∈ D, SumBall.norm (f x) = 1) :
    ∃ g : Plane → Plane, Continuous g ∧ Set.EqOn g f D ∧ {x | g x = 0}.Finite := by
  obtain ⟨a,S,v,h,_,l,r⟩ := match_sign d Set.finite_empty c.fst
  obtain ⟨b,T,w,j,e,k,t⟩ := match_sign d h c.snd
  let U := {x | 0 < (f x).1 * a x} ∪ {x | 0 < (f x).2 * b x}
  have o : IsOpen U := (isOpen_lt continuous_const (c.fst.mul v)).union
    (isOpen_lt continuous_const (c.snd.mul w))
  have p : D ⊆ U := by
    intro x m
    by_cases q : 1/2 ≤ |(f x).1|
    · exact .inl (l x m q)
    have z := u x m
    unfold SumBall.norm at z
    exact .inr (k x m (by linarith))
  obtain ⟨g,y,z,q⟩ := exists_continuous_zero_one_of_isClosed o.isClosed_compl d.isClosed
    (Set.disjoint_left.mpr (fun x i m => i (p m)))
  let F (x : Plane) := (g x*(f x).1+(1-g x)*a x,g x*(f x).2+(1-g x)*b x)
  refine ⟨F,by unfold F;fun_prop,?_,(grid_finite h j e).subset ?_⟩
  · intro x m
    have d : g x = 1 := z m
    simp [F,d]
  intro x m
  have d : F x = 0 := m
  by_cases i : x ∈ U
  · rcases i with i|i
    · exact (blend_ne i (q x) (congrArg Prod.fst d)).elim
    exact (blend_ne i (q x) (congrArg Prod.snd d)).elim
  have b : g x = 0 := y i
  simp [F,b] at d
  exact ⟨r x d.1,t x d.2⟩

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
