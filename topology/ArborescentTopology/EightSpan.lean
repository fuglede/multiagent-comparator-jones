import ArborescentTopology.EightLabels

/-!
# All eight translation directions are forced by two edge transitions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]
variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

def Large (H : Subgroup (Motion T)) : Prop :=
  Motion.Full (H : Set (Motion T)) ∧ ∃ x ∈ H, x.power = 1

theorem Large.conjugate {H L : Subgroup (Motion T)} (h : Large H)
    (y : Motion T) (p : ∀ x ∈ H, y*x*y⁻¹ ∈ L) : Large L := by
  obtain ⟨x,u,t⟩ := h.2
  refine ⟨Vertical.full_conjugate h.1 y p,_,p x u,?_⟩
  rw [Motion.power_mul,Motion.power_mul,Motion.power_inv]
  omega

namespace Eight

def basis := Pi.basisFun ℚ (Fin 8)

theorem shift (i : Fin 7) : rot (basis i.castSucc) = basis i.succ := by
  change next (basis i.castSucc) = basis i.succ
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [next,basis,Pi.single_apply,Fin.ext_iff]

theorem first : (r*l).power = 0 ∧ (r*l).shift = basis 0 := by
  refine ⟨rfl,?_⟩
  rw [Motion.shift_mul,show l.shift = 0 from rfl,map_zero,add_zero]
  funext j
  fin_cases j <;> norm_num [r,basis,Pi.single_apply,Fin.ext_iff]

theorem all {H : Subgroup (Motion rot)} (a : l ∈ H) (b : r ∈ H) (i : Fin 8) :
    ∃ x ∈ H, x.power = 0 ∧ x.shift = basis i := by
  induction i using Fin.induction with
  | zero => exact ⟨_,H.mul_mem b a,first⟩
  | succ i ih =>
    obtain ⟨x,p,t,v⟩ := ih
    obtain ⟨k,d⟩ := x.conjugate l t
    refine ⟨_,H.mul_mem (H.mul_mem a p) (H.inv_mem a),k,?_⟩
    rw [d,show l.power = 1 from rfl,zpow_one,v,shift]

theorem large {H : Subgroup (Motion rot)} (a : l ∈ H) (b : r ∈ H) : Large H := by
  refine ⟨⟨⟨l,a,one_ne_zero⟩,fun L t => ?_⟩,l,a,rfl⟩
  apply top_unique
  rw [← basis.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,p,u,v⟩ := all a b i
  exact v ▸ t x p u

end Eight

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
