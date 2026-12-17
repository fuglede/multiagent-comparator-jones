import ArborescentTopology.CircleWeights

/-!
# The span of the changes in an edge labeling has dimension at most c−s+1
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

variable {B : PlanarData π R} {c : Fin n → Bool}

namespace Coloring

variable {E : Type} [AddCommGroup E] [Module ℚ E]

def jump (π : Equiv.Perm (Visit n)) (x : Visit n → E) (i : Fin n) :=
  x (i,false) - x (π.symm (i,true))

def space (π : Equiv.Perm (Visit n)) (x : Visit n → E) :=
  Submodule.span ℚ (Set.range (jump π x))

def Flow (π : Equiv.Perm (Visit n)) (x : Visit n → E) :=
  ∀ i, x (i,false) + x (i,true) = x (π.symm (i,false)) + x (π.symm (i,true))

variable {x : Visit n → E}

omit [Module ℚ E] in
theorem Flow.other (a : Flow π x) (i : Fin n) :
    x (i,true) - x (π.symm (i,false)) = - jump π x i := by
  have := a i
  unfold jump
  rw [← sub_eq_zero] at this
  exact sub_eq_zero.mp (by convert this using 1;abel)

theorem cancellation (x : Visit n → E) (y : SeifertCycle π → ℚ) :
    ∑ v, y (circleOf π v) • (x v - x ((smooth π).symm v)) = 0 := by
  simp only [smul_sub,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [← Equiv.sum_comp (smooth π) (fun v => y (circleOf π v) • x ((smooth π).symm v))]
  simp only [circle_turn,Equiv.symm_apply_apply]

theorem Flow.relations (a : Flow π x) :
    LinearMap.range (incidence π) ≤ LinearMap.ker (Fintype.linearCombination ℚ (jump π x)) := by
  rintro _ ⟨y,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [Fintype.linearCombination_apply]
  have k := cancellation x y
  rw [Fintype.sum_prod_type] at k
  refine Eq.trans (Finset.sum_congr rfl ?_) k
  intro i _
  rw [Fintype.sum_bool]
  change (_ - _ : ℚ) • jump π x i = y _ • (x (i,true) - x (π.symm (i,false))) +
    y _ • jump π x i
  rw [a.other,smul_neg,sub_smul]
  abel

theorem Flow.bound (h : Flow π x) (B : PlanarData π R) (z : 0 < n) :
    finrank ℚ (space π x) + seifertCount π ≤ n+1 := by
  have t := Submodule.finrank_mono h.relations
  have a := incidence_rank B z
  have b := (Fintype.linearCombination ℚ (jump π x)).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination,finrank_pi,Fintype.card_fin] at b
  unfold space
  omega

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
