import ArborescentTopology.SurgeryPair

/-!
# The two rational substitutes and their covering manifolds
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods Three
attribute [local instance] Branched.two_pos

variable {x : Expr} {d e : Diagram}

/-- An arbitrary rational word gives an explicit solid-torus cover
of its crossing diagram, with the original slope, collar and axes. -/
theorem solid_word (a : x.box) :
    ∃ B : Exterior Solid (draw x), Meridian B.cover.port x.vec ∧
      Set.range B.cover.port = Set.range wall := by
  let g : M.Marking := ⟨(Ball.read x a).val,⟨0,0⟩⟩
  have t : g.linearPart.det = 1 := (Ball.read x a).unimodular
  have v : g.linearPart.act ⟨1,0⟩ = x.vec := Ball.read_vec x a
  let R := Piece.horizontal.mark g.linearPart g.offset t
  have j : Ball.Relative (Pillow.Geometry.action g.linearPart g.offset Ball.flat) (draw x).realize := by
    change Ball.Relative (Pillow.Geometry.action _ _ (Ball.slope ⟨1,0⟩)) _
    rw [action_slope _ _ _ t,v]
    exact rational_diagram a
  refine ⟨⟨(R.move j).cover,Axial.move (U := R) (standard_axial.mark g t) j,
    Bordered.move (U := R) (solid_bordered.mark g t) j,?_⟩,?_,?_⟩
  · rw [draw_vec]
    have k := standard_profile.mark g t
    rw [v] at k
    exact k
  · have u := rechart_meridian g t
    rw [v] at u
    exact u
  · change Set.range (wall ∘ (rechart g t).symm) = _
    rw [Set.range_comp,Set.range_eq_univ.mpr (rechart g t).symm.surjective,Set.image_univ]

theorem single_unit (t : Det d.raw.col e.raw.col) : SingleCycle d e := by
  have p := (d.raw.atVec.unit e.raw.atVec).mp t
  exact (odd_pair d e).mp (by unfold V.UnitVal at p;omega)

structure Substitute (e : Diagram) (x : Expr) : Prop where
  rational : x.box
  column : x.vec = e.raw.vec

theorem Substitute.matches (s : Substitute e x) : Matches e.raw.col x.col := by
  have t := x.atVec
  rw [s.column] at t
  exact ⟨e.raw.atVec.1.trans t.1.symm,e.raw.atVec.2.trans t.2.symm⟩

theorem Substitute.capped (s : Substitute e x) (t : Det d.raw.col e.raw.col) :
    Det d.raw.col (draw x).raw.col := by
  rw [draw_col]
  exact (Matches.same _).det s.matches t

theorem Substitute.knot (s : Substitute e x) (t : Det d.raw.col e.raw.col) :
    IsCircle (d.close (draw x)) ∧ V.UnitVal (value (d.polynomial (draw x))) ∧
      Raw.K d.raw.col x.col = (curvature (d.polynomial (draw x)) : Rat) := by
  have a := s.capped t
  have k := single_unit a
  have h := oriented_represents _ _ k
  exact ⟨single_circle _ _ k,h.unit a,by rw [← draw_col x];exact h.invariants.2⟩

theorem Substitute.cover (s : Substitute e x) (t : Det d.raw.col e.raw.col) :
    ∃ B : Exterior Solid (draw x),
      let C := (Piece.diagram d).cover
      let F := filling C B.cover
      Meridian B.cover.port e.raw.vec ∧ Set.range B.cover.port = Set.range wall ∧
      ClosedThree F.Space ∧ (∀ z, Subsingleton (First F.Space z)) ∧
      BranchMap (Three.round ∘ (filling_match C B.cover).map)
        (filling_match C B.cover).deck (d.close (draw x)) ∧
      Standard (filling_match C B.cover).deck := by
  obtain ⟨B,m,w⟩ := solid_word s.rational
  have u := (d.raw.atVec.unit (draw x).raw.atVec).mp (s.capped t)
  rw [s.column] at m
  exact ⟨B,m,w,(diagram_bordered d).manifold B.border,
    filling_unit (diagram_profile d (Primitive.of_pair u)) (diagram_extension d)
      B.profile solid_extension u,round_cover _ _,(diagram_axial _).close B.axial⟩

theorem substitutes (t : Det d.raw.col e.raw.col) :
    ∃ a b, Substitute d a ∧ Substitute e b := by
  obtain ⟨a,u,v,_⟩ := Splice.match_box d.raw.atVec e.raw.atVec t
  obtain ⟨b,w,z,_⟩ := Splice.match_box e.raw.atVec d.raw.atVec t.symm
  exact ⟨a,b,⟨u,v⟩,w,z⟩

end Jones.Arborescent.Pillow.Geometry.EvenFillings
