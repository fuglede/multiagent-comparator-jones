import ArborescentTopology.RibbonCross

/-!
# Isolating a single wire in a sum over all colorings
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

open Function

variable [Fintype ι] [DecidableEq ι]

theorem sum_wire (i : ι) (d : α) (F : (ι → α) → ℝ) :
    ∑ f, F f = ∑ g : {j // j ≠ i} → α, ∑ a,
      F (update ((Equiv.piSplitAt i (fun _ => α)).symm (d,g)) i a) := by
  let e := Equiv.piSplitAt i (fun _ => α)
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => congrArg F ?_
  funext j
  by_cases k : j = i
  · subst j
    simp [e,Equiv.piSplitAt_symm_apply]
  simp [e,Equiv.piSplitAt_symm_apply,k]

theorem at_wire (i : ι) (d : α) (F G : (ι → α) → ℝ)
    (h : ∀ f, ∑ a, F (update f i a) = ∑ a, G (update f i a)) :
    ∑ f, F f = ∑ f, G f := by
  rw [sum_wire i d,sum_wire i d G]
  exact Finset.sum_congr rfl (fun _ _ => h _)

omit [Fintype ι] [DecidableEq ι] in
theorem pinned (d : α) (F : α → ℝ) : ∑ a, same d a * F a = F d := by
  simp [same]

omit [Fintype α] [DecidableEq ι] in
theorem single_input (d : α) (f : ι → α) :
    ∏ i, same d (f i) = if f = fun _ => d then 1 else 0 := by
  split
  · subst f
    simp [same_self]
  rename_i u
  obtain ⟨i,l⟩ := Function.ne_iff.mp u
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm l))

theorem fixed_inputs (d : α) (F : α → ℝ) :
    ∑ f : Option ι → α, F (f none) * ∏ i, same d (f (some i)) = ∑ a, F a := by
  let e := Equiv.piOptionEquivProd (β:=fun _ : Option ι => α)
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ∑ f : ι → α, F a * ∏ i, same d (f i) = _
  simp [single_input]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
