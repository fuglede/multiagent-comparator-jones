import ArborescentTopology.PretzelTables

/-!
# An explicit affine transport on the signed factor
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

namespace Eight


def l : Motion rot := ⟨1,0⟩
def m : Motion rot := ⟨1,![0,-1,1,-1,0,0,-1,1]⟩
def r : Motion rot := ⟨-1,![1,0,0,0,0,0,0,0]⟩
def t : Motion rot := ⟨0,![1,-2,2,-1,0,1,-2,1]⟩

theorem pair : m = t * (l⁻¹ * (m*l)) := by
  apply Motion.ext
  · simp only [Motion.power_mul,Motion.power_inv]
    decide
  simp only [Motion.shift_mul,Motion.shift_inv,Motion.power_inv,l,m,t,
    zpow_zero,zpow_one,zpow_neg_one,map_zero,neg_zero,add_zero,zero_add]
  change m.shift = t.shift + prev m.shift
  funext i
  fin_cases i <;> norm_num [m,t,prev]

theorem triple : m * (r⁻¹*m) = t * (r⁻¹*(m*r⁻¹)) := by
  apply Motion.ext
  · simp only [Motion.power_mul,Motion.power_inv]
    decide
  simp only [Motion.shift_mul,Motion.shift_inv,Motion.power_inv,m,r,t,
    zpow_zero,zpow_one,neg_neg]
  change m.shift + next (- next r.shift + next m.shift) =
    t.shift + (- next r.shift + next (m.shift + next (- next r.shift)))
  funext i
  fin_cases i <;> norm_num [m,r,t,next]

theorem five : r*(l⁻¹*(r*(l⁻¹*(r*l)))) = t*(l⁻¹*(r*(l⁻¹*r))) := by
  apply Motion.ext
  · simp only [Motion.power_mul,Motion.power_inv]
    decide
  simp only [Motion.shift_mul,Motion.shift_inv,Motion.power_inv,l,r,t,
    zpow_zero,zpow_neg_one,map_zero,neg_zero,add_zero,zero_add]
  change r.shift + prev (prev (r.shift + prev (prev r.shift))) =
    t.shift + prev (r.shift + prev (prev r.shift))
  funext i
  fin_cases i <;> norm_num [r,t,prev]

theorem transport : Realizes (frame l r t) (Three.round '' Extremal.Signed 1) :=
  equations pair triple five

end Eight

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
