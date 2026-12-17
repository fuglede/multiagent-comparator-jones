import ArborescentTopology.SeriesSeparation

/-!
# Exactly three homeomorphism types admitting a trace at tensor level one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Examples FiveLetter

theorem distinct_splices :
    IsEmpty ((twoHands false false).Space ≃ₜ (twoHands true false).Space) := by
  obtain ⟨_,_,_,_,d,j,_⟩ := standard_splice (FamilyPoly.input 1 1) partner
  obtain ⟨_,_,_,_,t,k,_⟩ := standard_splice (FamilyPoly.input 1 0) partner
  exact ⟨fun e => Nat.one_ne_zero (cover_separation (n := 1) (p := 1) (q := 0)
    (by decide) (by decide) (by decide) d j t k e)⟩

theorem hand_parity (b c : Bool) :
    Nonempty ((twoHands b c).Space ≃ₜ (twoHands (b ^^ c) false).Space) := by
  cases c
  · cases b <;> exact ⟨Homeomorph.refl _⟩
  obtain ⟨e⟩ := hands_sign b true
  cases b <;> exact ⟨e.symm⟩

theorem classify_splices (b c i j : Bool) :
    Nonempty ((twoHands b c).Space ≃ₜ (twoHands i j).Space) ↔ (b ^^ c) = (i ^^ j) := by
  obtain ⟨f⟩ := hand_parity b c
  obtain ⟨g⟩ := hand_parity i j
  constructor
  · rintro ⟨e⟩
    have d := f.symm.trans (e.trans g)
    generalize (b ^^ c) = u at d ⊢
    generalize (i ^^ j) = v at d ⊢
    cases u <;> cases v
    · rfl
    · exact (distinct_splices.false d).elim
    · exact (distinct_splices.false d.symm).elim
    rfl
  intro t
  rw [t] at f
  exact ⟨f.trans g.symm⟩

def LevelModel (W : Type) [TopologicalSpace W] : Option Bool → Prop
  | none => Nonempty (trefoilSurgery.Space ≃ₜ W)
  | some b => Nonempty ((twoHands b false).Space ≃ₜ W)

variable {W : Type} [TopologicalSpace W]

theorem model_unique {i j : Option Bool} (a : LevelModel W i) (b : LevelModel W j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact ((surgery_not_splice _ _).false (a.some.trans b.some.symm)).elim
  · exact ((surgery_not_splice _ _).false (b.some.trans a.some.symm)).elim
  have v := (classify_splices _ false _ false).mp ⟨a.some.trans b.some.symm⟩
  simpa using v

theorem exactly_three [CompactSpace W] [T2Space W] (ρ : Marks) :
    HasTensorLevel W ρ 1 ↔ ∃! i, LevelModel W i := by
  rw [three_models]
  constructor
  · rintro (a|⟨b,h⟩)
    · exact ⟨none,a,fun _ k => model_unique k a⟩
    exact ⟨some b,h,fun _ k => model_unique k h⟩
  rintro ⟨_|b,t,_⟩
  · exact .inl t
  exact .inr ⟨b,t⟩

end Jones.Arborescent.Pillow.Geometry.Direct
