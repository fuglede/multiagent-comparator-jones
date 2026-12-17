import ArborescentTopology.OffPrimitive

/-!
# Reflection exchanges the left and right boundary transitions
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

open scoped Classical

variable {x : Tile} {i j : Bool}

open Patch
namespace Edges

variable {E F : Edges G} {a b : Cochain Boundary G}


def reverse (E : Edges G) : Edges G := ⟨E.r,E.l,E.b,E.t⟩

def flip (z : Tile) : Tile := (σ z.1,z.2)

theorem flip_cont : Continuous flip := by unfold flip;fun_prop

theorem flip_face (j) (x : Tile) :
    reflect (panel j x) = panel j (flip x) := by
  cases j
  · exact reflection_proj ((x.1 : ℝ), (x.2 : ℝ))
  change onSphere reflection (proj (-(x.1 : ℝ), (x.2 : ℝ))) =
    proj (-((σ x.1 : I) : ℝ), (x.2 : ℝ))
  rw [reflection_proj]
  refine proj_eq.mpr ⟨⟨1,0⟩,.inl ?_⟩
  simp [period,Pillow.J,coe_symm_eq]
  ring

theorem read_flip (E : Edges G) (j) (x : Tile) :
    E.read j (flip x) = E.reverse.read j x := by
  simp [read,jump,flip,reverse]
  have : (0:I) ≠ 1 := zero_ne_one
  grind

theorem Yields.reverse (h : E.Yields a) : E.reverse.Yields (pull a reflect) := by
  intro j
  have t := (h j).restrict flip_cont (U := tips) (by
    intro x w
    simp [tips,flip] at w ⊢
    grind)
  rw [show E.read j ∘ flip = E.reverse.read j from funext (E.read_flip j)] at t
  change Trivial tips (pull a (reflect ∘ panel j)) _
  rw [show reflect ∘ panel j = panel j ∘ flip from funext (flip_face j)]
  exact t

theorem Yields.of_match (h : E.Yields a) (l : Match corners a b) : E.Yields b :=
  fun i => (h i).of_match (l.restrict (panel_cont i) fun _ k => mt tips_iff.mp k)

end Edges

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
