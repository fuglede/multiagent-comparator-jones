import ArborescentTopology.SolidCollar

/-!
# Two embedded solid tori in a standard solid torus, meeting in an annulus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

def scaledPoint (i : Bool) (z : Branched.Coordinates) :=
  point z.1 (SumBall.scale i z.2.1) z.2.2.1 z.2.2.2

def part (i : Bool) : Solid → Solid :=
  scaledPoint i ∘ Function.surjInv atPoint_quotient.surjective

theorem part_point (i b s r a) :
    part i (point b s r a) = point b (SumBall.scale i s) r a := by
  let v := Function.surjInv atPoint_quotient.surjective (point b s r a)
  have e : atPoint v = point b s r a :=
    Function.rightInverse_surjInv atPoint_quotient.surjective _
  obtain ⟨h,k,d⟩ := point_eq.mp e
  exact point_eq.mpr ⟨h,k.imp_left (congrArg (SumBall.scale i)),d⟩

theorem part_embedding (i : Bool) : IsEmbedding (part i) := by
  have c : Continuous (part i) := by
    apply atPoint_quotient.continuous_iff.mpr
    apply continuous_prod_of_discrete_left.mpr
    intro b
    simp only [Function.comp_def,atPoint,part_point]
    exact (point_continuous b).comp (((scale_continuous i).comp continuous_fst).prodMk continuous_snd)
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y
  obtain ⟨b,s,r,a,rfl⟩ := point_onto x
  obtain ⟨j,t,u,d,rfl⟩ := point_onto y
  simp only [part_point,point_eq,(scale_inj i).eq_iff,imp_self]

theorem part_onto (x : Solid) : ∃ i y, part i y = x := by
  obtain ⟨b,s,r,a,rfl⟩ := point_onto x
  obtain ⟨i,t,rfl⟩ := scale_onto s
  exact ⟨i,_,part_point i b t r a⟩

theorem part_end (i : Bool) (z : Tube) :
    part i (wall (belt i z)) = wall (belt i z) := by
  obtain ⟨b,r,a,rfl⟩ := slot_onto z
  have e : SumBall.scale i (bit i) = bit i := Subtype.ext (by simp [SumBall.scale])
  rw [belt_slot,wall_end,part_point,e]

theorem part_joint (z : Tube) :
    part false (wall (belt true z)) = part true (wall (belt false z)) := by
  obtain ⟨b,r,a,rfl⟩ := slot_onto z
  rw [belt_slot,belt_slot,wall_end,wall_end,part_point,part_point,
    (scale_meet (bit true) (bit false)).mpr ⟨rfl,rfl⟩]

theorem part_meet (x y : Solid) : part false x = part true y ↔
    ∃ z, x = wall (belt true z) ∧ y = wall (belt false z) := by
  constructor
  · intro j
    obtain ⟨b,s,r,a,rfl⟩ := point_onto x
    obtain ⟨c,t,u,d,rfl⟩ := point_onto y
    have e := j
    rw [part_point,part_point,point_eq,scale_meet] at e
    have p : point b s r a = wall (belt true (slot b r a)) := by
      rw [belt_slot,wall_end,point_eq]
      exact ⟨rfl,e.2.1.imp_left And.left,Or.inl rfl,rfl⟩
    refine ⟨_,p,(part_embedding true).injective ?_⟩
    rw [← j,p,part_joint]
  rintro ⟨z,rfl,rfl⟩
  exact part_joint z

def joinedSolid := attachments standard standard

def combineSolid : joinedSolid.Space → Solid :=
  joinedSolid.combine (f := part false) (g := part true) part_joint

theorem combine_embedding : IsEmbedding combineSolid := by
  have c : Continuous combineSolid := joinedSolid.continuous_combine _
    (part_embedding false).continuous (part_embedding true).continuous
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro u v
  rcases joinedSolid.sides u with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases joinedSolid.sides v with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact fun h => congrArg joinedSolid.left ((part_embedding false).injective h)
  · exact fun h => joinedSolid.meet.mpr ((part_meet x y).mp h)
  · exact fun h => (joinedSolid.meet.mpr ((part_meet y x).mp h.symm)).symm
  exact fun h => congrArg joinedSolid.right ((part_embedding true).injective h)

theorem combine_onto : Function.Surjective combineSolid := by
  intro u
  obtain ⟨i,y,h⟩ := part_onto u
  cases i
  · exact ⟨joinedSolid.left y,h⟩
  exact ⟨joinedSolid.right y,h⟩

theorem combine_boundary (t : Torus) : combineSolid (outer standard standard t) = wall t := by
  obtain ⟨i,z,rfl⟩ := belt_onto t
  cases i
  · rw [outer_left]; exact part_end false _
  rw [outer_right]; exact part_end true _

end Jones.Arborescent.Pillow.Geometry.Charts
