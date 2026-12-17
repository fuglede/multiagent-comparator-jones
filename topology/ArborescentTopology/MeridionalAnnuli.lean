import ArborescentTopology.SphereExterior

/-!
# The annuli at a horizontal sum and meridian disks of the filling
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Graph

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i : Torus → X} {j : Torus → Y}

/-- Every circle of the annulus bounds an embedded transverse disk in
the solid torus, meeting its core once at the disk centre. -/
def Meridional (E : Realization i verticalChart) (l : Tube → X) :=
  ∀ s : I, ∃ d : Diamond → RoundThree, IsEmbedding d ∧
    (∀ a, d (rim a) = E.outside (l (s,a))) ∧
    (∀ z, d z ∈ Set.range E.outside ↔ SumBall.norm z.val = 1) ∧
    (∀ z, d z ∈ E.knot ↔ z = central)

def sliceAngle (b : Bool) (s : I) := phase (position b (2*(s:ℝ)-1)-1)

theorem wall_belt (b : Bool) (s : I) (a : Angle) :
    wall (verticalChart (belt b (s,a))) = (rim a,sliceAngle b s) := by
  rw [belt,vertical_chart]
  rfl

theorem meridional (E : Realization i verticalChart) (b : Bool) :
    Meridional E (i ∘ belt b) := by
  intro s
  let f (z : Diamond) : Solid := (z,sliceAngle b s)
  have k : IsEmbedding f := ((continuous_id.prodMk continuous_const :
    Continuous f).isClosedEmbedding fun _ _ h => congrArg Prod.fst h).isEmbedding
  refine ⟨E.tube ∘ f,E.joint.right.comp k,?_,?_,?_⟩
  · intro a
    rw [Function.comp_apply,Function.comp_apply,E.on_wall,wall_belt]
  · intro z
    rw [Function.comp_apply,E.meets,rim_boundary]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨_,congrArg Prod.fst h⟩
    rintro ⟨u,h⟩
    exact ⟨(u,sliceAngle b s),Prod.ext h rfl⟩
  intro z
  constructor
  · rintro ⟨a,h⟩
    exact (congrArg Prod.fst (E.joint.right.injective h)).symm
  rintro rfl
  exact ⟨_,rfl⟩

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

theorem meridional_sum (E : Realization C.port verticalChart)
    (F : Realization D.port verticalChart) :
    let P := attachments C D
    Joint P.l P.r P.left P.right ∧ Spans P.left P.right ∧
    Meridional E P.l ∧ Meridional F P.r :=
  ⟨ports _,(attachments C D).sides,meridional E true,meridional F false⟩

end Jones.Arborescent.Pillow.Geometry.Direct
