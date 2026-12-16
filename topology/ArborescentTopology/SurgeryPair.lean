import ArborescentTopology.SeifertStates

/-!
# Two oriented knot diagrams on the same exterior for every primitive input
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods Three
attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : Diagram}

/-- The two manifold covers are made by attaching one solid torus
to the same X. The change of attachment is the torus map in
`surgery_map`. Its action on the two generators is `surgery_periods`. -/
theorem Exterior.pair (U : Exterior X d) (h : d.raw.vec = eta) (l : LocalExtension X) :
    Framing U.cover mu eta ∧
    circles d (box false) = circles d (box true) ∧
    writhe d (box true) = writhe d (box false) - 2 ∧
    (∀ i, IsCircle (d.close (box i)) ∧ V.UnitVal (value (d.polynomial (box i))) ∧
      ClosedThree (U.filled i).Space ∧
      Nonempty ((U.filled i).Space ≃ₜ
        (Branched.closure (K := d.close (box i)) ⟨d,box i,Screen.ambient_refl _⟩).Space) ∧
      (∀ x, Subsingleton (First (U.filled i).Space x)) ∧
      Identifies (U.filled i) U.cover standard (across (marking i)) ∧
      (Set.range (U.filled i).left)ᶜ = (U.filled i).right '' (Set.range wall)ᶜ ∧
      IsEmbedding ((U.filled i).right ∘ core) ∧ IsEmbedding (U.disk i) ∧
      (∀ z, U.disk i z ∈ Set.range (U.filled i).left ↔ SumBall.norm z.val = 1) ∧
      ∀ t : ℝ, U.disk i (rim (Patch.phase (-t))) =
        (U.filled i).left (U.cover.port (line (direction i) ⟨1,0⟩ t))) := by
  refine ⟨U.preferred h l,common_circles _,(one_switch h).2.2,fun i => ?_⟩
  exact ⟨single_circle _ _ (one_cycle h i),(even_derivative h i).1,(U.closed i).1,
    U.same_cover i,U.first h l i,U.gluing i,U.outside i,(U.core_knot i).1,U.disk_meridian i⟩

theorem primitive_pair (d : Diagram) (p : Primitive d.raw.vec) :
    ∃ (e : Diagram) (U : Exterior (Piece.diagram d).X e),
      Splice.Chart d.raw.col e.raw.col ∧ e.raw.vec = eta ∧ Framing U.cover mu eta ∧
      (∀ i, IsCircle (e.close (box i)) ∧ V.UnitVal (value (e.polynomial (box i))) ∧
        ClosedThree (U.filled i).Space ∧
        Identifies (U.filled i) U.cover standard (across (marking i)) ∧
        (∀ x, Subsingleton (First (U.filled i).Space x))) ∧
      derivative (e.polynomial (box true)) - derivative (e.polynomial (box false)) =
        f d.raw.col + 1 := by
  obtain ⟨e,⟨U⟩,k,h⟩ := normalize d p
  obtain ⟨m,_,_,a⟩ := U.pair h (diagram_extension d)
  refine ⟨e,U,k,h,m,fun i => ?_,by rw [k.preserves,derivative_difference h]⟩
  obtain ⟨v,u,c,_,b,j,_⟩ := a i
  exact ⟨v,u,c,j,b⟩

def reference := draw (Examples.hand false)

theorem reference_column : reference.raw.col = Exceptional.base := by
  rw [reference,draw_col]
  apply Raw.eqC <;> decide +kernel

theorem reference_vec : reference.raw.vec = eta :=
  (draw_vec _).trans (Examples.single false).slope

theorem reference_difference :
    derivative (reference.polynomial (box true)) -
      derivative (reference.polynomial (box false)) = 24 := by
  rw [derivative_difference reference_vec,reference_column]
  decide +kernel

end Jones.Arborescent.Pillow.Geometry.EvenFillings
