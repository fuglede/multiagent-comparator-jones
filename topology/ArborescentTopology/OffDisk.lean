import ArborescentTopology.OffReflect

/-!
# Agreement on the twice-punctured attaching disks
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


def side (E : Edges G) (i : Bool) := if i then E.r else E.l

theorem panel_disk {d : Diamond} (h : panel j x = disk i d) : x.1 ≠ bit (!i) := by
  intro t
  have v : panel j x = disk (!i) (bar x.2) := by
    rw [disk_bar]
    apply panel_eq.mpr
    exact ⟨Prod.ext t rfl,.inr (border_iff.mpr (by cases i <;> simp [t,bit]))⟩
  have q := (disk_eq.mp (v.symm.trans h)).2.resolve_left (by cases i <;> decide)
  linarith [bar_norm x.2]

theorem same_read (l : E.side i = F.side i) (m : E.b = F.b) (n : E.t = F.t)
    (u : x.1 ≠ bit (!i)) (j : Bool) :
    ∀ᶠ y in 𝓝 x, E.read j y = F.read j y := by
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_ne_nhds u)]
    with y e
  cases i <;> simp [bit,side] at e l <;> simp [read,jump,m,n,e,l]

theorem Yields.agree (v : E.Yields a) (w : F.Yields b) {z : Boundary}
    (k : z ∉ corners) (h : ∀ i x, panel i x = z →
      ∀ᶠ y in 𝓝 x, E.read i y = F.read i y) :
    ∀ᶠ y in 𝓝 z, a z y = b z y := by
  have t (i) (x) (l : panel i x = z) : ∀ᶠ y in 𝓝 x, a z (panel i y) = b z (panel i y) := by
    subst z
    have u := mt tips_iff.mpr k
    have e := h i x rfl
    filter_upwards [v i x u,w i x u,e] with y m n t
    change pull a (panel i) x y = pull b (panel i) x y
    apply mul_right_cancel (b := E.read i x)
    rw [m,e.self_of_nhds,n,t]
  exact across panel_joint panel_spans (t false) (t true)

theorem Yields.unique (v : E.Yields a) (w : E.Yields b) : Match corners a b :=
  fun _ k => v.agree w k (fun _ _ _ => Eventually.of_forall fun _ => rfl)

theorem Yields.disk_match (v : E.Yields a) (w : F.Yields b)
    (l : E.side i = F.side i) (m : E.b = F.b) (n : E.t = F.t) :
    Match (disk i ⁻¹' corners) (pull a (disk i)) (pull b (disk i)) := by
  intro d k
  exact (disk_continuous i).continuousAt.eventually
    (v.agree w (z := disk i d) k fun _ _ e => same_read l m n (panel_disk e) _)

end Edges

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
