import ArborescentTopology.RegionSubgroup

/-!
# An obstruction to projections from flat transport on the knot complement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

open Module Patch

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

/-- The complement admits flat affine transport whose group cannot
be reduced to one with smaller translation span or zero exponent. -/
def Represents (K : Set RoundThree) (T : E ≃ₗ[ℚ] E) : Prop :=
  ∃ c : Cochain RoundThree (Motion T), FlatOff K c ∧
    ∀ H : Subgroup (Motion T), Reduces K c H → Motion.Full (H : Set (Motion T))

theorem Represents.transport (b : Represents K T) (φ : RoundThree ≃ₜ RoundThree) :
    Represents (φ '' K) T := by
  obtain ⟨c,h,hc⟩ := b
  refine ⟨pull c φ.symm,?_,fun H ⟨f,v⟩ => hc H ⟨f ∘ φ,?_⟩⟩
  · intro x l
    obtain ⟨g,t⟩ := h (φ.symm x) (fun u => l ⟨_,u,φ.apply_symm_apply x⟩)
    exact ⟨g ∘ φ.symm,(φ.symm.continuous.continuousAt.eventually t).mono
      (fun y a => a.pullback φ.symm.continuous.continuousAt rfl)⟩
  · intro x l
    have r : φ x ∉ φ '' K := by
      rintro ⟨z,k,d⟩
      exact l (φ.injective d ▸ k)
    filter_upwards [φ.continuous.continuousAt.eventually (v _ r)] with y d
    simpa only [Function.comp_apply,pull,Homeomorph.symm_apply_apply] using d

theorem Represents.ambient {L : Set RoundThree} (b : Represents K T) (a : Ambient K L) :
    Represents L T := by
  obtain ⟨H,_,rfl⟩ := a
  exact b.transport _

theorem Represents.bound [FiniteDimensional ℚ E] (b : Represents K T)
    {e : Angle ≃ₜ K} {D : Crossings K n} {π : Equiv.Perm (Visit n)}
    (P : Projection K n) (k : 0 < n) (p : CircuitOrder.Next (D.index e) π) :
    finrank ℚ E + seifertCount π ≤ n+1 := by
  obtain ⟨c,h,hc⟩ := b
  have : Nonempty K := ⟨e 0⟩
  have := e.compactSpace
  obtain ⟨A⟩ := h.labels P
  obtain ⟨B,hB⟩ := A.diagram h P k p
  exact Coloring.dehn_bound B k hB (hc _ (A.region_reduction h P e)) (Set.Subset.refl _)

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
