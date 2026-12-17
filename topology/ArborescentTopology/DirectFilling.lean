import ArborescentTopology.DirectCover

/-!
# Round sphere fillings of zero-curvature caps
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Laurent Examples Jones.TL₂.SecondOrder
variable {x y : Expr} {n : ℤ}

theorem single (h : Det x.col y.col) : SingleCycle (draw x) (draw y) := by
  apply EvenFillings.single_unit
  rwa [draw_col,draw_col]

theorem trivial (h : Phase (pair x.col y.col)) : AllClosures join x y := by
  have d : Det x.col y.col := h.1
  have r := draw_represents x y (single d)
  have f : (curvature (polynomial (draw x) (draw y)) : ℚ) = 0 :=
    r.invariants.2.symm.trans h.2
  have t : curvature (polynomial (draw x) (draw y)) = 0 := by exact_mod_cast f
  exact below_48 r (r.unit d) (by omega)

theorem marked_cap (g : M.Marking) (t : g.linearPart.det = 1) :
    ∃ B : Cap (g.linearPart.act ⟨1,0⟩),
      Axial B.cover ∧ B.cover.port = wall ∘ (rechart g t).symm := by
  let R := Piece.horizontal.mark g.linearPart g.offset t
  have u : Ball.Relative (action g.linearPart g.offset Ball.flat)
      (Ball.slope (g.linearPart.act ⟨1,0⟩)) := by
    change Ball.Relative (action _ _ (Ball.slope ⟨1,0⟩)) _
    rw [action_slope _ _ _ t]
    exact .refl _
  have j : Set.range (wall ∘ (rechart g t).symm) = Set.range wall := by
    rw [Set.range_comp,Set.range_eq_univ.mpr (rechart g t).symm.surjective,Set.image_univ]
  exact ⟨⟨(R.move u).cover,rechart_meridian g t,standard_profile.mark g t,j⟩,
    Axial.move (U := R) (standard_axial.mark g t) u,rfl⟩

/-- Choose any unimodular marking of the filling solid torus with
the specified meridian. The filling is homeomorphic to the round sphere. -/
theorem round_filling (h : Phase (pair x.col y.col)) (a : y.box)
    (g : M.Marking) (t : g.linearPart.det = 1) (u : g.linearPart.act ⟨1,0⟩ = y.vec) :
    ∃ B : Cap y.vec, B.cover.port = wall ∘ (rechart g t).symm ∧
      Axial B.cover ∧ Nonempty ((filled (piece x).cover B).Space ≃ₜ RoundThree) := by
  have c := marked_cap g t
  rw [u] at c
  obtain ⟨B,b,r⟩ := c
  have e : Placed join y (Ball.slope y.vec) := ((placed y).rational_eq a) ▸ placed y
  exact ⟨B,r,b,Comparison.sphere_of_unknot (round_cover _ _) ((axial x).close b)
    (trivial h _ _ (placed x) e)⟩

/-- The two cap charts used in the family. -/
def verticalMark : M.Marking := ⟨⟨0,-1,1,0⟩,⟨0,0⟩⟩
def horizontalMark : M.Marking := ⟨M.one,⟨0,0⟩⟩

theorem vertical_fill (h : Good x n) :
    ∃ B : Cap ⟨0,1⟩, B.cover.port = wall ∘ (rechart verticalMark (by decide)).symm ∧
      Axial B.cover ∧ Nonempty ((filled (piece x).cover B).Space ≃ₜ RoundThree) :=
  round_filling (y := turn3 .flat) h.flat (by exact True.intro)
    verticalMark (by decide) (by decide)

theorem horizontal_fill :
    ∃ B : Cap ⟨1,0⟩, B.cover.port = wall ∘ (rechart horizontalMark (by decide)).symm ∧
      Axial B.cover ∧ Nonempty ((filled (piece partner).cover B).Space ≃ₜ RoundThree) :=
  round_filling (x := partner) (y := .flat) end_data.2.2.2.2.1 (by exact True.intro)
    horizontalMark (by decide) (by decide)

end Jones.Arborescent.Pillow.Geometry.Direct
