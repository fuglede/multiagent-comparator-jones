import ArborescentTopology.ExtendSector

/-!
# The meridian-preserving torus decomposition after a regular fibre filling
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}
    (E : Realization (horizontal_sum C D).port (Homeomorph.refl _))

theorem seam_belt (b : Bool) (v : Tube) : seam (belt b v) = belt (!b) v := by
  obtain ⟨t,u⟩ := v
  obtain ⟨w,rfl⟩ := phase_quotient.surjective u
  change lift reflection (phase (position b (2*t.val-1)),phase w) = _
  rw [lift_reflection,belt]
  cases b <;> simp [position]

namespace Realization

def one := E.outside ∘ (attachments C D).left
def two := E.outside ∘ (attachments C D).right

theorem internal :
    Joint (C.port ∘ belt true) (D.port ∘ belt false) E.one E.two := by
  let H := attachments C D
  refine ⟨E.joint.left.comp H.left_embedding,E.joint.left.comp H.right_embedding,?_⟩
  intro x y
  exact E.joint.left.injective.eq_iff.trans H.meet

theorem on_sector (x : (attachments C D).Space) (b : Bool) (z : Layer) :
    E.outside x = E.tube (sector b z) ↔ x = outer C D (belt b z.2) ∧ depth z = 0 := by
  rw [E.joint.meet]
  constructor
  · rintro ⟨t,rfl,k⟩
    obtain ⟨rfl,e⟩ := sector_wall.mp (show wall t = sector b z from k.symm)
    exact ⟨rfl,e⟩
  rintro ⟨rfl,k⟩
  exact ⟨_,rfl,(sector_wall.mpr ⟨rfl,k⟩).symm⟩

theorem extend_left (c : Bordered C.port) :
    ∃ F, Enlarged C.port false E.one E.tube F := by
  refine enlarge c E.internal.left E.joint.right ?_
  intro x z
  rw [one,Function.comp_apply,E.on_sector,outer_left,
    (attachments C D).left_embedding.injective.eq_iff]

theorem extend_right (d : Bordered D.port) :
    ∃ F, Enlarged D.port true E.two E.tube F := by
  refine enlarge d E.internal.right E.joint.right ?_
  intro x z
  rw [two,Function.comp_apply,E.on_sector,outer_right,
    (attachments C D).right_embedding.injective.eq_iff]

variable {E} {F : X → RoundThree} {G : Y → RoundThree}
    (c : Enlarged C.port false E.one E.tube F)
    (d : Enlarged D.port true E.two E.tube G)

include c d

theorem full_seam (t : Torus) : F (C.port t) = G (D.port (seam t)) := by
  obtain ⟨b,v,rfl⟩ := belt_onto t
  rw [seam_belt]
  cases b
  · rw [Bool.not_false,c.attached,d.attached]
  exact (c.fixed v).trans ((E.internal.touch v).trans (d.fixed v).symm)

theorem locus {p : RoundThree} (x : p ∈ Set.range F) (y : p ∈ Set.range G) :
    ∃ t, F (C.port t) = p := by
  rw [c.range] at x
  rw [d.range] at y
  rcases x with ⟨x,rfl⟩|⟨z,rfl⟩ <;> rcases y with ⟨y,h⟩|⟨w,h⟩
  · obtain ⟨v,rfl,_⟩ := (E.internal.meet _ _).mp h.symm
    exact ⟨_,c.fixed v⟩
  · obtain ⟨a,_⟩ := (E.on_sector _ true w).mp h.symm
    rw [outer_right] at a
    obtain ⟨v,rfl,_⟩ := (attachments C D).meet.mp a
    exact ⟨_,c.fixed v⟩
  · obtain ⟨a,_⟩ := (E.on_sector _ false z).mp h
    rw [outer_left] at a
    obtain ⟨v,_,rfl⟩ := (attachments C D).meet.mp a.symm
    exact ⟨_,(full_seam c d (belt true v)).trans (by rw [seam_belt];exact (d.fixed v).trans h)⟩
  have t := sector_eq.mp (E.joint.right.injective h.symm)
  exact ⟨_,(c.attached z.2).trans (congrArg E.tube
    (sector_top (b := false) (z := z) (t.2.2.resolve_left (by decide))).symm)⟩

theorem torus_joint : Joint C.port (D.port ∘ seam) F G := by
  refine ⟨c.embedding,d.embedding,?_⟩
  intro x y
  constructor
  · intro j
    obtain ⟨t,h⟩ := locus c d ⟨x,rfl⟩ ⟨y,j.symm⟩
    exact ⟨t,c.embedding.injective h.symm,d.embedding.injective
      (j.symm.trans (h.symm.trans (full_seam c d t)))⟩
  rintro ⟨t,rfl,rfl⟩
  exact full_seam c d t

theorem torus_span : Spans F G := by
  intro z
  change z ∈ Set.range F ∨ z ∈ Set.range G
  rw [c.range,d.range]
  rcases E.covers z with ⟨x,rfl⟩|⟨y,rfl⟩
  · rcases (attachments C D).sides x with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl (.inl ⟨_,rfl⟩)
    exact .inr (.inl ⟨_,rfl⟩)
  rcases sector_span y with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact .inl (.inr ⟨_,rfl⟩)
  exact .inr (.inr ⟨_,rfl⟩)

end Realization

end Jones.Arborescent.Pillow.Geometry.Direct
