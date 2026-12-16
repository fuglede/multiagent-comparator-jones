import ArborescentTopology.NormalizeExterior

/-!
# Both branched fillings as explicit solid-torus attachments
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods Three
attribute [local instance] Branched.two_pos

def marking (i : Bool) : M.Marking := ⟨⟨number i,-1,1,0⟩,⟨0,0⟩⟩
theorem mark_det (i : Bool) : (marking i).linearPart.det = 1 := by cases i <;> rfl
theorem mark_column (i : Bool) : (marking i).linearPart.act ⟨1,0⟩ = column i := by
  cases i <;> rfl

def markedSolid (i : Bool) :=
  Piece.horizontal.mark (marking i).linearPart (marking i).offset (mark_det i)

theorem cap_move (i : Bool) :
    Ball.Relative (Pillow.Geometry.action (marking i).linearPart (marking i).offset Ball.flat)
      (box i).realize := by
  change Ball.Relative (Pillow.Geometry.action _ _ (Ball.slope ⟨1,0⟩)) _
  rw [action_slope _ _ _ (mark_det i),mark_column]
  exact cap_relative i

def cap (i : Bool) : TangleCover Solid (box i).realize :=
  ((markedSolid i).move (cap_move i)).cover

theorem cap_axial (i : Bool) : Axial (cap i) :=
  Axial.move (U := markedSolid i) (standard_axial.mark (marking i) (mark_det i)) _

theorem cap_border (i : Bool) : Bordered (cap i).port :=
  Bordered.move (U := markedSolid i) (solid_bordered.mark (marking i) (mark_det i)) _

theorem cap_meridian (i : Bool) : Meridian (cap i).port (column i) := by
  rw [← mark_column]
  exact rechart_meridian (marking i) (mark_det i)

theorem cap_profile (i : Bool) : Profile (cap i).port (column i) := by
  rw [← mark_column]
  exact standard_profile.mark (marking i) (mark_det i)

theorem cap_wall (i : Bool) : Set.range (cap i).port = Set.range wall := by
  change Set.range (wall ∘ (rechart (marking i) (mark_det i)).symm) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr (rechart _ _).symm.surjective,Set.image_univ]

namespace Exterior

variable {X : Type} [TopologicalSpace X] {d : Diagram}
variable (U : Exterior X d)

abbrev filled (i : Bool) := filling U.cover (cap i)

theorem gluing (i : Bool) :
    Identifies (U.filled i) U.cover standard (across (marking i)) :=
  marked_identification U.cover standard (marking i) (mark_det i)

theorem outside (i : Bool) :
    (Set.range (U.filled i).left)ᶜ = (U.filled i).right '' (Set.range wall)ᶜ := by
  ext z
  constructor
  · intro j
    rcases (U.filled i).sides z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact (j ⟨x,rfl⟩).elim
    exact ⟨y,fun e => j ((meets_left U.cover (cap i) y).mpr ((cap_wall i).symm ▸ e)),rfl⟩
  rintro ⟨y,k,rfl⟩ h
  exact k (cap_wall i ▸ (meets_left U.cover (cap i) y).mp h)

variable [CompactSpace X] [T2Space X]

theorem closed (i : Bool) :
    ClosedThree (U.filled i).Space ∧
    BranchMap (Three.round ∘ (filling_match U.cover (cap i)).map)
      (filling_match U.cover (cap i)).deck (d.close (box i)) ∧
    Standard (filling_match U.cover (cap i)).deck :=
  ⟨U.border.manifold (cap_border i),round_cover _ _,U.axial.close (cap_axial i)⟩

theorem first (h : d.raw.vec = ⟨1,0⟩) (l : LocalExtension X) (i : Bool)
    (x : (U.filled i).Space) : Subsingleton (First (U.filled i).Space x) :=
  filling_unit U.profile l (cap_profile i) solid_extension
    (by rw [h];cases i <;> exact .inl rfl) x

theorem same_cover (i : Bool) :
    Nonempty ((U.filled i).Space ≃ₜ
      (Branched.closure (K := d.close (box i)) ⟨d,box i,Screen.ambient_refl _⟩).Space) :=
  Comparison.presented _ (U.closed i).2.1 (U.closed i).2.2 (Screen.ambient_refl _)

end Exterior

end Jones.Arborescent.Pillow.Geometry.EvenFillings
