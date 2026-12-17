import ArborescentTopology.OffClosure

/-!
# Reducing the signed pretzel representation to three finite lists of equations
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

open Patch

attribute [local irreducible] Ball.pt


open Comparison (edge_embedding hemi hemi_eq hemi_embed)
variable {A B : Set Ball} {E F : Edges G} {a b : Cochain Ball G} {i : Bool}


open Extremal

theorem closed_rational {v : V} (x : Raw.Expr) (h : x.box) (u : V.Projective v x.vec) :
    IsClosed (slope v) := by
  obtain ⟨f,t,k,_⟩ := (slope_arcs x h).1
  rw [slope_sign u,← k]
  exact (isCompact_range t.continuous).isClosed

def frame (l r t : G) : Edges G := ⟨l,r,1,t⟩

theorem pretzel {l m r t : G} (d : (frame l m t).Rows 2 (-1))
    (e : (frame m r t).Rows 3 1) (f : (frame l r t).Rows 5 (-1)) :
    Realizes (frame l r t) (Three.round '' Signed 1) := by
  obtain ⟨_,u⟩ := d.fill (by decide) (by exact .inr rfl)
    (closed_rational (Extremal.two false) (by trivial) (.inl rfl))
  obtain ⟨_,v⟩ := e.fill (by decide) (by exact .inl rfl)
    (closed_rational (Extremal.three false) (by trivial) (.inl rfl))
  obtain ⟨_,w⟩ := f.fill (by decide) (by exact .inr rfl)
    (closed_rational (Extremal.five true) (by trivial) (.inr rfl))
  rw [Signed,montesinos,numerator,reflected_slope,← Direct.halves_round]
  exact triple u v w rfl rfl rfl

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
