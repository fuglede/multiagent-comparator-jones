import ArborescentTopology.OffTable

/-!
# Building a primitive on the complement of the two arcs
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

variable {q p : ℤ}

namespace Edges

variable {E : Edges G} {a : Cochain Boundary G}


namespace Rows

variable (A : Rows E q p)

def value (i : Bool) (x : Tile) :=
  E.read i x * (if i then A.g else A.f) (row q p i x)

def glue : Boundary → G :=
  Function.extend (panel false) (A.value false)
    (Function.extend (panel true) (A.value true) (fun _ => 1))

theorem reads (h : 0 < q) (u : V.UnitVal p) (k : x ∉ tips) (i) :
    A.glue (panel i x) = A.value i x := by
  have t (y) : A.glue (panel false y) = A.value false y :=
    (panel_embed false).injective.extend_apply _ _ _
  cases i
  · exact t _
  by_cases a : ∃ y, panel false y = panel true x
  · obtain ⟨y,e⟩ := a
    obtain ⟨rfl,z⟩ := panel_eq.mp e
    rw [← e,t]
    simpa [value,read] using A.seam h u k (z.resolve_left (by decide))
  rw [glue,Function.extend_apply' _ _ _ a,(panel_embed _).injective.extend_apply]

theorem trivial (h : 0 < q) (u : V.UnitVal p) (y : E.Yields a) (i)
    (k : panel i x ∉ lines ⟨q,p⟩) :
    PrimitiveAt (pull a (panel i)) (A.glue ∘ panel i) x := by
  have w : panel i x ∉ corners := fun v => k (edge_tip _ v)
  have m := mt tips_iff.mpr w
  filter_upwards [y i x m,row_near u k,(panel_cont i).continuousAt.eventually
    (corners_closed.isOpen_compl.mem_nhds w)] with z t v b
  simp only [Function.comp_apply,A.reads h u m,A.reads h u (mt tips_iff.mpr b),
    value,v,← mul_assoc,t]

theorem primitive (h : 0 < q) (u : V.UnitVal p) (y : E.Yields a) :
    Trivial (lines ⟨q,p⟩) a A.glue := by
  intro z k
  apply across panel_joint panel_spans
  · rintro x rfl
    exact A.trivial h u y false k
  rintro x rfl
  exact A.trivial h u y true k

include A in
theorem over (h : 0 < q) (u : V.UnitVal p) (y : E.Yields a)
    (l : Away corners a) (k : IsClosed (slope ⟨q,p⟩)) :
    ExtendsOver (slope ⟨q,p⟩) a :=
  over_slope k l (A.primitive h u y)

end Rows

end Edges

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
