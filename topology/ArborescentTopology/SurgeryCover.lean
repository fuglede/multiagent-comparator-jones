import ArborescentTopology.Reparametrize

/-!
# Identification of both signed triple covers with the unit trefoil surgery
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples Graph Extremal

theorem surgery_cap :
    ∃ U : (piece (five false)).X ≃ₜ Solid, ∀ t,
      U ((piece (five false)).cover.port (seam t)) =
        wall (surgeryChart (preferredChart t)) := by
  let g := seam.trans (preferredChart.trans surgeryChart)
  have f (u v : ℝ) : (g (phase u,phase v)).2 =
      Homeomorph.addRight (phase 1)
        (phase (-((five false).vec.p:ℝ)*u+(five false).vec.q*v)) := by
    change (surgeryChart (preferredChart (lift Geometry.reflection (phase u,phase v)))).2 =
      phase (-((1:ℤ):ℝ)*u+((5:ℤ):ℝ)*v+1)
    rw [lift_reflection,preferred_apply,surgery_apply]
    apply congrArg phase
    push_cast
    ring
  obtain ⟨U,h⟩ := solid_coordinates (x := five false) (by trivial) g _ f
  refine ⟨U,fun t => ?_⟩
  rw [h]
  exact congrArg (wall ∘ surgeryChart ∘ preferredChart) (seam.symm_apply_apply _)

theorem surgery_cover : Nonempty ((tripleCover false).Space ≃ₜ trefoilSurgery.Space) :=
  surgery_equivalence (piece (pairBox false)).cover (piece (five false)).cover surgery_cap

theorem signed_surgery (b : Bool) :
    Nonempty ((tripleCover b).Space ≃ₜ trefoilSurgery.Space) := by
  obtain ⟨f⟩ := triple_first b
  obtain ⟨e⟩ := surgery_cover
  exact ⟨f.symm.trans e⟩

theorem factor_surgery {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}
    (h : BranchMap r τ K) (j : Standard τ) (u : Factor K) :
    Nonempty (W ≃ₜ trefoilSurgery.Space) := by
  obtain ⟨b,⟨f⟩⟩ := triple_model h j u
  obtain ⟨e⟩ := signed_surgery b
  exact ⟨f.symm.trans e⟩

end Jones.Arborescent.Pillow.Geometry.Direct
