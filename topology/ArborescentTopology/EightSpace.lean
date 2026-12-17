import ArborescentTopology.OffPretzel

/-!
# The eight-dimensional companion action for the fifteenth cyclotomic polynomial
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


abbrev Vec := Fin 8 → ℚ

def next (x : Vec) : Vec :=
  ![-x 7,x 0+x 7,x 1,x 2-x 7,x 3+x 7,x 4-x 7,x 5,x 6+x 7]

def prev (x : Vec) : Vec :=
  ![x 1+x 0,x 2,x 3-x 0,x 4+x 0,x 5-x 0,x 6,x 7+x 0,-x 0]

def rot : Vec ≃ₗ[ℚ] Vec where
  toFun := next
  invFun := prev
  map_add' x y := by
    funext i
    fin_cases i <;> simp [next] <;> ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp [next] <;> ring
  left_inv x := by
    funext i
    fin_cases i <;> simp [next,prev]
  right_inv x := by
    funext i
    fin_cases i <;> simp [next,prev]

theorem rank : Module.finrank ℚ Vec = 8 :=
  (Module.finrank_pi ℚ).trans (Fintype.card_fin _)

theorem fixed {x : Vec} (e : rot x = x) : x = 0 := by
  have a (i) := congrFun (show next x = x from e) i
  have l := a 0
  have m := a 1
  have n := a 2
  have o := a 3
  have p := a 4
  have q := a 5
  have r := a 6
  have s := a 7
  simp [next] at l m n o p q r s
  funext i
  fin_cases i <;> simp <;> linarith

end Eight

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
