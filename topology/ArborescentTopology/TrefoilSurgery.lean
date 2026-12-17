import ArborescentTopology.MirrorHands

/-!
# A trefoil in the round sphere with a preferred boundary basis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples

/-- The basis change sends the old slope (6,-1) to the vertical
direction. In the new coordinates the meridian is horizontal. -/
def preferredMark : M.Marking := ⟨⟨1,6,0,1⟩,⟨0,0⟩⟩
def preferredChart := rechart preferredMark (by decide)

def trefoilPiece := (piece (pairBox false)).mark preferredMark.linearPart
  preferredMark.offset (by decide)

theorem preferred_apply (u v : ℝ) :
    preferredChart (phase u,phase v) = (phase (u+6*v),phase v) := by
  change lift _ (wrap (u,v)) = wrap (u+6*v,v)
  rw [lift_wrap]
  simp [preferredMark,affine,shift,linear]

theorem preferred_on_port (t : Torus) :
    trefoilPiece.cover.port (preferredChart t) = (piece (pairBox false)).cover.port t :=
  congrArg (piece (pairBox false)).cover.port (preferredChart.symm_apply_apply _)

theorem preferred_exterior :
    ∃ E : Realization trefoilPiece.cover.port (Homeomorph.refl _), TorusKnot E.knot 2 3 := by
  obtain ⟨_,_,_,⟨T⟩⟩ := left_data (Examples.single false)
  obtain ⟨E,k⟩ := hand_chart false T
  have v (t) : ((Homeomorph.refl Torus) (preferredChart.symm t)).2 =
      (Homeomorph.refl Angle) t.2 := by
    obtain ⟨t,rfl⟩ := preferredChart.surjective t
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨⟨u,v⟩,rfl⟩ := wrap_quotient.surjective t
    change phase v = (preferredChart (phase u,phase v)).2
    rw [preferred_apply]
  obtain ⟨F,j⟩ := fibre_chart (j := trefoilPiece.cover.port) E preferredChart.symm
    (fun t => rfl) _ v
  refine ⟨F,?_⟩
  exact (congrArg (fun K => TorusKnot K 2 3) (j.trans k)).mpr (trefoil _ T)

theorem preferred_profile : Profile trefoilPiece.cover.port ⟨0,1⟩ := by
  have a : Primitive (pairBox false).vec := ⟨0,-1,rfl⟩
  have d : Profile trefoilPiece.cover.port ⟨0,-1⟩ :=
    (profile a).1.mark preferredMark (by decide)
  exact d.reverse

/-- Inclusion sends (a,b) to a. Thus the meridian generates the
abelianization of the exterior and the longitude generates the kernel. -/
theorem preferred_coordinates (z : Plane) :
    Coordinates trefoilPiece.cover.embedding.continuous ⟨0,1⟩ z := by
  have := trefoilPiece.cover.connected
  exact preferred_profile.coordinates _ (profile (x := pairBox false) ⟨0,-1,rfl⟩).2 z

/-- The new solid's angular coordinates on an exterior point (s,t)
are (t,s-t). Its disk boundary therefore attaches along (1,1). -/
def surgeryChart := Direct.exchange.trans
  (rechart ⟨M.twist (-1),⟨0,0⟩⟩ (by decide))

theorem surgery_apply (u v : ℝ) :
    surgeryChart (phase u,phase v) = (phase v,phase (u-v)) := by
  change lift _ (wrap (v,u)) = wrap (v,u-v)
  rw [lift_wrap]
  simp [M.twist,affine,shift,linear,sub_eq_add_neg]
  rw [add_comm (-v)]

def surgery {X : Type} [TopologicalSpace X] {A : Set Ball} (C : TangleCover X A) :
    Branched.Ports Torus X Solid :=
  ⟨C.port ∘ preferredChart.symm,wall ∘ surgeryChart,
    C.embedding.comp preferredChart.symm.isEmbedding,wall_embedding.comp surgeryChart.isEmbedding⟩

def trefoilSurgery := surgery (piece (pairBox false)).cover

theorem surgery_disk :
    ∃ D : Diamond → trefoilSurgery.Space, IsEmbedding D ∧
      (∀ x, D x ∈ Set.range trefoilSurgery.left ↔ SumBall.norm x.val = 1) ∧
      ∀ t : ℝ, D (rim (phase t)) =
        trefoilSurgery.left (trefoilSurgery.l (phase t,phase t)) := by
  let j (x : Diamond) : Solid := (x,phase 0)
  refine ⟨trefoilSurgery.right ∘ j,
    trefoilSurgery.right_embedding.comp (solid_meridian _).1,?_,?_⟩
  · intro x
    change (∃ y, trefoilSurgery.left y = trefoilSurgery.right (j x)) ↔ _
    rw [← show j x ∈ Set.range wall ↔ SumBall.norm x.val = 1 from wall_iff _]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨z,_,e⟩ := trefoilSurgery.meet.mp h
      exact ⟨surgeryChart z,e.symm⟩
    rintro ⟨t,h⟩
    obtain ⟨z,rfl⟩ := surgeryChart.surjective t
    rw [← h]
    exact ⟨_,trefoilSurgery.seam z⟩
  intro t
  rw [trefoilSurgery.seam]
  change _ = trefoilSurgery.right (wall (surgeryChart (phase t,phase t)))
  rw [surgery_apply,sub_self]
  rfl

theorem meridian_disk (E : Realization trefoilPiece.cover.port (Homeomorph.refl _)) :
    ∃ D : Diamond → RoundThree, IsEmbedding D ∧
      (∀ x, D x ∈ Set.range E.outside ↔ SumBall.norm x.val = 1) ∧
      ∀ t : ℝ, D (rim (phase t)) =
        E.outside (trefoilPiece.cover.port (phase t,phase 0)) := by
  let j (x : Diamond) : Solid := (x,phase 0)
  refine ⟨E.tube ∘ j,E.joint.right.comp (solid_meridian _).1,?_,?_⟩
  · intro x
    exact (E.meets _).trans (wall_iff _)
  exact fun t => (E.on_wall (phase t,phase 0)).symm

end Jones.Arborescent.Pillow.Geometry.Direct
