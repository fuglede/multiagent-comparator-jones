import ArborescentTopology.RibbonInput

/-!
# One step of cap propagation in the full partition sum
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

open Function

variable [DecidableEq ι] {Q : ι → Block α} {z : Pair α}
    {o : ι × Bool → Option (ι × Bool)} {S : Set (ι × Bool)} {w : ι × Bool}
    {f : Option (ι × Bool) → Pair α}

variable [Fintype α] [Fintype ι]

def partialSum (Q : ι → Block α) (z : Pair α) (o : ι × Bool → Option (ι × Bool))
    (S : Set (ι × Bool)) (t : Option (ι × Bool)) : ℝ :=
  ∑ f, cup (f t) * (∏ i, factor Q z o S f i) * cup (f none)

omit [Fintype α] in
theorem Ready.rest (p : Ready o S w) {U : Set (ι × Bool)}
    (l : S ⊆ U) (t : U ⊆ Insert.insert w S) (Q : ι → Block α) (z : Pair α)
    (f : Option (ι × Bool) → Pair α) (a) :
    ∏ i, factor Q z o U (update f (some w) a) i =
      factor Q z o U (update f (some w) a) w.1 *
        ∏ i ∈ Finset.univ.erase w.1, factor Q z o S f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w.1)]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i h => ?_)
  exact p.outside (Finset.mem_erase.mp h).1 l t Q z f a

theorem Ready.step (p : Ready o S w) (k : ∀ i, Sliding (Q i)) (z : Pair α) :
    partialSum Q z o S (some w) = partialSum Q z o (Insert.insert w S) (o w) := by
  apply at_wire (some w) z
  intro f
  simp only [p.rest (Subset.rfl : S ⊆ S) (subset_insert w S),
    p.rest (subset_insert w S) Subset.rfl,update_self,
    update_of_ne (show none ≠ some w from by simp),update_of_ne p.output,← mul_assoc,
    ← Finset.sum_mul]
  rw [p.at_tile (k _)]

theorem finished (Q : ι → Block α) (z : Pair α) (o) :
    partialSum Q z o univ none = (Fintype.card α:ℝ) := by
  have t (f : Option (ι × Bool) → Pair α) :
      ∏ i, factor Q z o univ f i = ∏ w, same z (f (some w)) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,factor,tile,mem_univ,decide_true,ite_true]
    exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  unfold partialSum
  simp_rw [t,mul_right_comm (cup _)]
  rw [fixed_inputs z (fun a => cup a * cup a),cup_close]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
