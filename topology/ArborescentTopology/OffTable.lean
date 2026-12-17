import ArborescentTopology.OffRows

/-!
# The edge equations for a primitive off two slope arcs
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


structure Rows (E : Edges G) (q p : ℤ) where
  f : ℤ → G
  g : ℤ → G
  left : ∀ k, 0 ≤ k → k < q → f k = E.l * g k
  right : ∀ k, 0 ≤ k → k < q → f (k-p) = E.r * g (k+p)
  bottom : f (if p = 1 then -1 else 0) = E.b * g (if p = 1 then 0 else -1)
  top : f (q + if p = 1 then -1 else 0) = E.t * g (q + if p = 1 then 0 else -1)

theorem Rows.seam (A : Rows E q p) (h : 0 < q) (u : V.UnitVal p)
    (k : x ∉ tips) (w : x ∈ border) :
    A.f (row q p false x) = E.jump x * A.g (row q p true x) := by
  have t (r : x.1 = 0 ∨ x.1 = 1) :
      0 ≤ ⌊(q:ℝ)*x.2.val⌋ ∧ ⌊(q:ℝ)*x.2.val⌋ < q := by
    have v : x.2.val < 1 := lt_of_le_of_ne x.2.prop.2
      (fun z => k ⟨r,.inr (Subtype.ext z)⟩)
    have m : (0:ℝ) < q := by exact_mod_cast h
    exact ⟨Int.floor_nonneg.mpr (mul_nonneg m.le x.2.prop.1),
      Int.floor_lt.mpr (mul_lt_of_lt_one_right m v)⟩
  by_cases b : x.1 = 0
  · obtain ⟨m,n⟩ := t (.inl b)
    simpa [jump,row,rise,b] using A.left _ m n
  by_cases c : x.1 = 1
  · obtain ⟨m,n⟩ := t (.inr c)
    simpa [jump,row,rise,c,Int.floor_sub_intCast] using A.right _ m n
  have r := ((border_iff.mp w).resolve_left b).resolve_left c
  obtain ⟨d,e⟩ := row_ends (q := q) u k r
  rw [d,e]
  rcases r with o|o
  · simpa [o,jump,b,c] using A.bottom
  simpa [o,jump,b,c] using A.top

end Edges

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
