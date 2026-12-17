import ArborescentTopology.EightSpace

/-!
# Three group equations suffice for the pretzel construction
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

variable {l m r t : G}


def pairRows (a : m = t * (l⁻¹ * (m*l))) : (frame l m t).Rows 2 (-1) where
  f k := if k = 0 then l else if k = 1 then m*l else m
  g k := if k = -1 then l else if k = 0 then 1 else l⁻¹ * (m*l)
  left k u v := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp [frame]
  right k u v := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> norm_num [frame]
  bottom := by norm_num [frame]
  top := by norm_num [frame]; exact a

def tripleRows (a : m * (r⁻¹*m) = t * (r⁻¹*(m*r⁻¹))) :
    (frame m r t).Rows 3 1 where
  f k := if k = -1 then 1 else if k = 0 then m else if k = 1 then m*r⁻¹ else m*(r⁻¹*m)
  g k := if k = 0 then 1 else if k = 1 then r⁻¹ else if k = 2 then r⁻¹*m else r⁻¹*(m*r⁻¹)
  left k u v := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> norm_num [frame]
  right k u v := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> norm_num [frame]
  bottom := by norm_num [frame]
  top := by norm_num [frame]; exact a

def fiveRows (a : r*(l⁻¹*(r*(l⁻¹*(r*l)))) = t*(l⁻¹*(r*(l⁻¹*r)))) :
    (frame l r t).Rows 5 (-1) where
  f k := if k = 0 then l else if k = 1 then r*l else if k = 2 then r else
    if k = 3 then r*(l⁻¹*(r*l)) else if k = 4 then r*(l⁻¹*r) else r*(l⁻¹*(r*(l⁻¹*(r*l))))
  g k := if k = -1 then l else if k = 0 then 1 else if k = 1 then l⁻¹*(r*l) else
    if k = 2 then l⁻¹*r else if k = 3 then l⁻¹*(r*(l⁻¹*(r*l))) else l⁻¹*(r*(l⁻¹*r))
  left k u v := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> norm_num [frame]
  right k u v := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> norm_num [frame]
  bottom := by norm_num [frame]
  top := by norm_num [frame]; exact a

theorem equations (a : m = t * (l⁻¹ * (m*l))) (b : m * (r⁻¹*m) = t * (r⁻¹*(m*r⁻¹)))
    (c : r*(l⁻¹*(r*(l⁻¹*(r*l)))) = t*(l⁻¹*(r*(l⁻¹*r)))) :
    Realizes (frame l r t) (Three.round '' Extremal.Signed 1) :=
  pretzel (pairRows a) (tripleRows b) (fiveRows c)

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
