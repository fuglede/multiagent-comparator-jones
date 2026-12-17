import ArborescentTopology.Jordan

/-!
# The two complementary regions along a strand of a projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Winding Patch

variable {K : Set RoundThree} {n : ℕ}

namespace Projection

variable (P : Projection K n)

variable (D : Crossings K n) (e : Angle ≃ₜ K)

def curve : Curve (Fin n) where
  run := P.project ∘ e
  cont := P.project_cont.comp e.continuous
  l := e.symm ∘ D.hi
  r := e.symm ∘ D.lo
  left := e.symm.injective.comp D.distinct
  right := e.symm.injective.comp (low_injective D)
  disjoint i j t := D.disjoint i j (e.symm.injective t)
  cross i := by
    simp only [Function.comp_apply,e.apply_symm_apply]
    exact P.project_eq.mpr (D.same i)
  pairs x y h := by
    rcases D.pair _ _ (P.project_eq.mp h) with t|⟨i,⟨l,r⟩|⟨l,r⟩⟩
    · exact .inl (e.injective t)
    · exact .inr ⟨i,.inl ⟨e.eq_symm_apply.mpr l,e.eq_symm_apply.mpr r⟩⟩
    exact .inr ⟨i,.inr ⟨e.eq_symm_apply.mpr l,e.eq_symm_apply.mpr r⟩⟩

theorem curve_range : Set.range (P.curve D e).run = P.shadow := by
  change Set.range (P.project ∘ e) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
  rfl

def touching (x : K) := {U ∈ rooms P.shadow | P.project x ∈ frontier U}

/-- On an open parameter interval free of crossings, exactly the
same two complementary regions touch each point of the strand. -/
theorem strand {a b : ℝ} (h : a < b) (k : b < a+2)
    (s : ∀ t ∈ Set.Ioo a b, ∀ i, e (phase t) ≠ D.hi i ∧ e (phase t) ≠ D.lo i) :
    ∃ U V, U ≠ V ∧ ∀ t ∈ Set.Ioo a b, P.touching (e (phase t)) = {U,V} := by
  have v : (P.curve D e).Free a b := by
    rintro _ ⟨t,m,rfl⟩ i
    exact ⟨fun z => (s t m i).1 (e.eq_symm_apply.mp z),
      fun z => (s t m i).2 (e.eq_symm_apply.mp z)⟩
  obtain ⟨U,V,g,d⟩ := (P.curve D e).both k v h
  refine ⟨U,V,g,fun t m => ?_⟩
  have l := d t m
  rw [P.curve_range] at l
  exact l

end Projection

end Jones.Arborescent.Pillow.Geometry.Screen
