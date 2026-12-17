import ArborescentTopology.BlockBall

/-!
# Two three-balls in the filling tube with common end disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Patch Three Graph

theorem belt_end (b : Bool) (z : Tube) :
    belt b z = belt (!b) z ↔ EndPoint z.1 := by
  obtain ⟨c,r,a,rfl⟩ := slot_onto z
  have t : EndPoint (slot c r a).1 ↔ r = 1 := by
    change EndPoint (Branched.bar c r) ↔ _
    cases c <;> simp only [EndPoint,Branched.bar,sign,ite_true,ite_false,Bool.false_eq_true,
      Subtype.ext_iff,show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl] <;>
      grind [r.prop.1]
  rw [t]
  cases b
  · rw [Bool.not_false,belt_meet,fold_slot,norm_ring]
  rw [Bool.not_true,eq_comm,belt_meet,fold_slot,norm_ring]

theorem angle_eq {b c : Bool} {s t : I} :
    sliceAngle b s = sliceAngle c t ↔ s = t ∧ (b = c ∨ EndPoint s) := by
  have u : belt b (s,0) = belt c (t,0) ↔ sliceAngle b s = sliceAngle c t := by
    rw [← verticalChart.injective.eq_iff,belt,belt,vertical_chart,vertical_chart,
      Prod.mk.injEq]
    exact and_iff_right rfl
  rw [← u]
  constructor
  · intro j
    obtain rfl : s = t := congrArg Prod.fst (belt_inj j)
    by_cases h : b = c
    · exact ⟨rfl,.inl h⟩
    rw [show c = !b by cases b <;> cases c <;> simp_all] at j
    exact ⟨rfl,.inr ((belt_end b _).mp j)⟩
  rintro ⟨rfl,rfl|h⟩
  · rfl
  by_cases k : b = c
  · rw [k]
  rw [show c = !b by cases b <;> cases c <;> simp_all]
  exact (belt_end b _).mpr h

theorem angle_onto (a : Angle) : ∃ b s, sliceAngle b s = a := by
  obtain ⟨z,u⟩ := verticalChart.surjective (0,a)
  obtain ⟨b,⟨s,w⟩,rfl⟩ := belt_onto z
  rw [belt,vertical_chart] at u
  exact ⟨b,s,congrArg Prod.snd u⟩

def slab (b : Bool) (z : Block) : Solid := (z.1,sliceAngle b z.2)
def side (v : Tube) : Block := (rim v.2,v.1)

theorem side_embedding : IsEmbedding side := by
  have c : Continuous side := (rim_continuous.comp continuous_snd).prodMk continuous_fst
  exact (c.isClosedEmbedding fun _ _ h => Prod.ext (congrArg Prod.snd h)
    (rim_injective (congrArg Prod.fst h))).isEmbedding

theorem slab_embedding (b : Bool) : IsEmbedding (slab b) := by
  have c : Continuous (sliceAngle b) := by
    apply phase_quotient.continuous.comp
    cases b <;> simp only [position,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
  have u : Continuous (slab b) := continuous_fst.prodMk (c.comp continuous_snd)
  exact (u.isClosedEmbedding fun z w h => Prod.ext (Prod.mk.inj h).1
    (angle_eq.mp (Prod.mk.inj h).2).1).isEmbedding

theorem slab_meet (b : Bool) (z w : Block) :
    slab b z = slab (!b) w ↔ z = w ∧ EndPoint z.2 := by
  rw [slab,slab,Prod.mk.injEq,angle_eq]
  have e : b ≠ !b := by cases b <;> decide
  simp only [e,false_or,← and_assoc,Prod.ext_iff]

theorem slab_span (b : Bool) : Spans (slab b) (slab (!b)) := by
  rintro ⟨d,a⟩
  obtain ⟨c,s,rfl⟩ := angle_onto a
  by_cases k : c = b
  · subst c;exact .inl ⟨(d,s),rfl⟩
  rw [show c = !b by cases b <;> cases c <;> simp_all]
  exact .inr ⟨(d,s),rfl⟩

theorem slab_side (b : Bool) (v : Tube) :
    slab b (side v) = wall (verticalChart (belt b v)) :=
  (wall_belt b v.1 v.2).symm

theorem side_skin (v : Tube) : Skin (side v) :=
  .inl ((rim_boundary _).mpr ⟨_,rfl⟩)

theorem skin_cases {z : Block} (h : Skin z) :
    (∃ v, side v = z) ∨ EndPoint z.2 := by
  rcases h with j|j
  · obtain ⟨a,r⟩ := (rim_boundary z.1).mp j
    exact .inl ⟨(z.2,a),Prod.ext r rfl⟩
  exact .inr j

end Jones.Arborescent.Pillow.Geometry.Direct
