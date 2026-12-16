import ArborescentTopology.Filling

/-!
# The two closed annuli above the end disks of a tangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open SumBall
attribute [local instance] two_pos
attribute [local irreducible] ringAt

abbrev Tube := I × Angle

def belt (i : Bool) (z : Tube) : Torus :=
  (phase (position i (2*(z.1:ℝ)-1)),z.2)

def reverseTube (z : Tube) : Tube := (σ z.1,-z.2)

def bar (b : Bool) (r : I) : I :=
  ⟨(1+sign b*r)/2, by
    cases b <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true] <;>
      constructor <;> linarith [r.prop.1,r.prop.2]⟩

theorem bar_eq {b c r u} : bar b r = bar c u ↔ r = u ∧ (b = c ∨ r = 0) := by
  have g : ((0:I):ℝ) = 0 := rfl
  cases b <;> cases c <;> simp only [bar,sign,ite_true,ite_false,Bool.false_eq_true,
    Subtype.ext_iff,g] <;> grind [r.prop.1,u.prop.1]

def slot (b : Bool) (r : I) (a : Angle) : Tube := (bar b r,turnAngle b a)

theorem slot_onto (z : Tube) : ∃ b r a, slot b r a = z := by
  obtain ⟨t,a⟩ := z
  have e : ∃ b r, bar b r = t := by
    rcases le_total (2*(t:ℝ)) 1 with h|h
    · refine ⟨false,⟨1-2*(t:ℝ),by constructor <;> linarith [t.prop.1]⟩,Subtype.ext ?_⟩
      simp [bar,sign]
    · refine ⟨true,⟨2*(t:ℝ)-1,by constructor <;> linarith [t.prop.2]⟩,Subtype.ext ?_⟩
      simp [bar,sign]
  obtain ⟨b,r,h⟩ := e
  exact ⟨b,r,turnAngle b a,Prod.ext h (by cases b <;> simp [slot,turnAngle])⟩

theorem belt_slot (i b r a) : belt i (slot b r a) = (theta b i r,turnAngle b a) := by
  refine Prod.ext ?_ rfl
  change phase (position i (2*(bar b r:ℝ)-1)) = theta b i r
  cases b
  · change _ = phase (-position i r)
    rw [phase_iff]
    cases i
    · exact ⟨0,by simp [bar,position,sign];ring⟩
    · exact ⟨1,by simp [bar,position,sign];ring⟩
  change _ = phase (position i r)
  rw [show 2*(bar true r:ℝ)-1 = r by simp [bar,sign];ring]

theorem belt_onto (z : Torus) : ∃ i v, belt i v = z := by
  obtain ⟨t,a⟩ := z
  obtain ⟨b,i,r,rfl⟩ := theta_onto t
  refine ⟨i,slot b r (turnAngle b a),?_⟩
  rw [belt_slot]
  cases b <;> simp [turnAngle]

theorem belt_inj {i j : Bool} {v w : Tube} (h : belt i v = belt j w) : v = w := by
  obtain ⟨b,r,a,rfl⟩ := slot_onto v
  obtain ⟨c,u,d,rfl⟩ := slot_onto w
  rw [belt_slot,belt_slot,Prod.mk.injEq,theta_eq] at h
  exact Prod.ext (bar_eq.mpr ⟨h.1.1,h.1.2.2⟩) h.2

theorem belt_embedding (i) : IsEmbedding (belt i) := by
  have c : Continuous (belt i) :=
    (phase_quotient.continuous.comp
      (show Continuous (fun z : Tube => position i (2*(z.1:ℝ)-1)) by
        cases i <;> simp [position] <;> fun_prop)).prodMk continuous_snd
  exact (c.isClosedEmbedding (fun _ _ h => belt_inj h)).isEmbedding

theorem belt_neg (i v) : -belt i v = belt i (reverseTube v) := by
  obtain ⟨b,r,a,rfl⟩ := slot_onto v
  have e : reverseTube (slot b r a) = slot (!b) r a := by
    apply Prod.ext
    · apply Subtype.ext
      cases b <;> simp [reverseTube,slot,bar,sign,coe_symm_eq] <;> ring
    · cases b <;> simp [reverseTube,slot,turnAngle]
  rw [e,belt_slot,belt_slot]
  exact Prod.ext (theta_neg b i r) (by cases b <;> simp [turnAngle])

theorem belt_ends (v : Tube) : ∃ d, ∀ i, forget (belt i v) = disk i d := by
  obtain ⟨b,r,a,rfl⟩ := slot_onto v
  exact ⟨ringAt r a,fun i => by rw [belt_slot,forget_end]⟩

theorem over_disk (i : Bool) (t : Torus) {d} (h : forget t = disk i d) :
    ∃ v, belt i v = t := by
  obtain ⟨r,a,rfl⟩ := ring_onto d
  have e : forget t = forget (belt i (slot true r a)) := by rw [belt_slot,forget_end,h]
  rcases (forget_eq ..).mp e with e|e
  · exact ⟨_,e.symm⟩
  · exact ⟨_,(belt_neg ..).symm.trans e.symm⟩

def fold (v : Tube) := (belt_ends v).choose

theorem fold_def (i v) : forget (belt i v) = disk i (fold v) := (belt_ends v).choose_spec i

theorem fold_slot (b r a) : fold (slot b r a) = ringAt r a := by
  have t := fold_def false (slot b r a)
  rw [belt_slot,forget_end] at t
  exact (disk_eq.mp t.symm).1

theorem belt_meet (v : Tube) : belt false v = belt true v ↔ norm (fold v).val = 1 := by
  obtain ⟨b,r,a,rfl⟩ := slot_onto v
  rw [belt_slot,belt_slot,Prod.mk.injEq,theta_eq,fold_slot,norm_ring]
  simp

theorem fold_quotient : IsQuotientMap fold := by
  apply IsQuotientMap.of_surjective_continuous
  · intro d
    obtain ⟨r,a,rfl⟩ := ring_onto d
    exact ⟨_,fold_slot false r a⟩
  have e := ((disk_continuous false).isClosedEmbedding (fun _ _ h => (disk_eq.mp h).1)).isEmbedding
  apply e.continuous_iff.mpr
  rw [show disk false ∘ fold = forget ∘ belt false from funext (fun z => (fold_def _ z).symm)]
  exact forget_continuous.comp (belt_embedding _).continuous

theorem fold_orbit (v w : Tube) : fold v = fold w ↔ v = w ∨ v = reverseTube w := by
  have a : Function.Injective (disk false) := fun _ _ h => (disk_eq.mp h).1
  rw [← a.eq_iff,← fold_def,← fold_def,forget_eq,belt_neg,
    (belt_embedding false).injective.eq_iff,(belt_embedding false).injective.eq_iff]

theorem annulus : BranchMap fold reverseTube (Set.range endpoint) := by
  refine ⟨fold_quotient,(unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd.neg,
    ?_,fold_orbit,?_⟩
  · intro v
    simp [reverseTube]
  intro v
  rw [← (belt_embedding false).injective.eq_iff,← belt_neg,← four_marks,fold_def]
  change _ ↔ Path.Corner _
  rw [marked_iff]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨(false,b),by rw [← h,disk_mark]⟩
  rintro ⟨⟨i,b⟩,h⟩
  rw [← disk_mark] at h
  exact ⟨b,(disk_eq.mp h).1⟩

end Jones.Arborescent.Pillow.Geometry.Branched
