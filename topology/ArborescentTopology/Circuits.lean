import ArborescentTopology.Segments

/-!
# Gluing two injective paths into an embedded additive circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

open Patch (Angle phase phase_iff phase_quotient period_reduce)

def halfCircle (z : Bool × I) := phase (Disk.side z.1 (z.2 : ℝ))

theorem halves_onto : Function.Surjective halfCircle := by
  intro x
  obtain ⟨r, rfl⟩ := phase_quotient.surjective x
  obtain ⟨k, a, b⟩ := period_reduce r
  rcases le_total 0 (r - 2*k) with h | h
  · refine ⟨(false, ⟨_, h, b⟩), ?_⟩
    exact phase_iff.mpr ⟨-k, show r - 2*k = r + 2*((-k : ℤ) : ℝ) by push_cast; ring⟩
  · let t : I := ⟨-(r - 2*k), by constructor <;> linarith⟩
    refine ⟨(true, t), phase_iff.mpr ⟨-k, ?_⟩⟩
    change - -(r - 2*k) = r + 2*((-k : ℤ) : ℝ)
    push_cast
    ring

theorem halves_quotient : IsQuotientMap halfCircle := by
  refine .of_surjective_continuous halves_onto (continuous_prod_of_discrete_left.mpr ?_)
  intro b
  apply phase_quotient.continuous.comp
  cases b <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem half_eq (i : Bool) (s t : I) : halfCircle (i,s) = halfCircle (i,t) ↔ s = t := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  obtain ⟨k, e⟩ := phase_iff.mp h
  have v := s.prop
  have w := t.prop
  have z : k = 0 := by
    rcases lt_trichotomy k 0 with l | l | l
    · have a : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      cases i <;> simp [Disk.side] at e <;> linarith [v.1,v.2,w.1,w.2]
    · exact l
    · have a : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      cases i <;> simp [Disk.side] at e <;> linarith [v.1,v.2,w.1,w.2]
  subst k
  apply Subtype.ext
  cases i <;> simpa [Disk.side] using e

theorem halves_meet (s t : I) :
    halfCircle (false,s) = halfCircle (true,t) ↔ (s=0 ∧ t=0) ∨ (s=1 ∧ t=1) := by
  constructor
  · intro h
    obtain ⟨k, e⟩ := phase_iff.mp h
    change (s : ℝ) = -(t : ℝ) + 2*k at e
    rcases le_or_gt k 0 with l | l
    · have a : (k : ℝ) ≤ 0 := by exact_mod_cast l
      left
      constructor <;> apply Subtype.ext <;> simp only [show ((0 : I) : ℝ) = 0 from rfl] <;> linarith [s.prop.1, t.prop.1]
    · have a : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      right
      constructor <;> apply Subtype.ext <;> simp only [show ((1 : I) : ℝ) = 1 from rfl] <;> linarith [s.prop.2, t.prop.2]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact phase_iff.mpr ⟨0, by norm_num [Disk.side]⟩
    · exact phase_iff.mpr ⟨1, by norm_num [Disk.side]⟩

variable {X : Type} [TopologicalSpace X]

def IsCircle (A : Set X) := Nonempty (Angle ≃ₜ A)

theorem Segment.circuit [T2Space X] {A B : Set X} {x y}
    (a : Segment A x y) (b : Segment B x y)
    (m : ∀ z ∈ A, z ∈ B → z = x ∨ z = y) : IsCircle (A ∪ B) := by
  obtain ⟨p, i, rfl⟩ := a
  obtain ⟨q, j, rfl⟩ := b
  have cross (s t : I) : p s = q t ↔ (s=0 ∧ t=0) ∨ (s=1 ∧ t=1) := by
    constructor
    · intro h
      rcases m _ ⟨s,rfl⟩ ⟨t,h.symm⟩ with e | e
      · exact Or.inl ⟨i (e.trans p.source.symm), j (h.symm.trans (e.trans q.source.symm))⟩
      · exact Or.inr ⟨i (e.trans p.target.symm), j (h.symm.trans (e.trans q.target.symm))⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp
  let f : Bool × I → ↥(Set.range p ∪ Set.range q) := fun z =>
    if z.1 then ⟨q z.2, Or.inr ⟨_, rfl⟩⟩ else ⟨p z.2, Or.inl ⟨_, rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨_, ⟨t,rfl⟩ | ⟨t,rfl⟩⟩
    · exact ⟨(false,t),rfl⟩
    · exact ⟨(true,t),rfl⟩
  have c : Continuous f := by
    apply continuous_prod_of_discrete_left.mpr
    rintro (_|_)
    · exact p.continuous.subtype_mk _
    · exact q.continuous.subtype_mk _
  suffices h : ∀ z w, halfCircle z = halfCircle w ↔ f z = f w by
    exact ⟨(common_quotient halves_quotient (.of_surjective_continuous onto c) h).choose⟩
  rintro ⟨(_|_),s⟩ ⟨(_|_),t⟩ <;> rw [Subtype.ext_iff]
  · exact (half_eq _ _ _).trans i.eq_iff.symm
  · exact (halves_meet s t).trans (cross s t).symm
  · exact eq_comm.trans (((halves_meet t s).trans (cross t s).symm).trans eq_comm)
  · exact (half_eq _ _ _).trans j.eq_iff.symm

end Jones.Arborescent.Pillow.Geometry.Diagram
