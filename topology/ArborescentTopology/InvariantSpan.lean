import ArborescentTopology.AffineLabels

/-!
# Closure of affine meridian differences under the linear part
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

variable {B : PlanarData π R} {c : Fin n → Bool}

namespace Coloring

variable {E : Type} [AddCommGroup E] [Module ℚ E]

variable {T : E →ₗ[ℚ] E} {f : R → E}

theorem differences_in_image (h : B.Coherent c) (a : Rule π (label (B.graph c) T f))
    (v w : Visit n) :
    label (B.graph c) T f v - label (B.graph c) T f w ∈
      (space π (difference (B.graph c) f)).map (LinearMap.id - T) := by
  let L := space π (difference (B.graph c) f)
  let N := L.map (LinearMap.id - T)
  let r := label (B.graph c) T f
  apply (Submodule.Quotient.eq N).mp
  apply constant B (N.mkQ ∘ r) _ v w
  rintro i (_|_)
  · exact congrArg N.mkQ (a i)
  apply Eq.symm
  apply (Submodule.Quotient.eq N).mpr
  refine Submodule.mem_map.mpr ⟨_,?_,(change h a i).symm⟩
  have t : jump π (difference (B.graph c) f) i ∈ L :=
    Submodule.subset_span (Set.mem_range_self i)
  cases c i
  · exact t
  exact L.neg_mem t

variable [FiniteDimensional ℚ E]

theorem stable (h : B.Coherent c) (a : Rule π (label (B.graph c) T f)) :
    space π (difference (B.graph c) f) =
      (space π (difference (B.graph c) f)).map (LinearMap.id - T) := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (Submodule.finrank_map_le _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨v,w,t⟩ := jump_label h T f i
  rw [t]
  exact differences_in_image h a v w

theorem differences (h : B.Coherent c) (a : Rule π (label (B.graph c) T f))
    (v w : Visit n) :
    label (B.graph c) T f v - label (B.graph c) T f w ∈ space π (difference (B.graph c) f) := by
  rw [stable h a]
  exact differences_in_image h a v w

theorem invariant (h : B.Coherent c) (a : Rule π (label (B.graph c) T f))
    {x : E} (k : x ∈ space π (difference (B.graph c) f)) :
    T x ∈ space π (difference (B.graph c) f) := by
  have d : x - T x ∈ space π (difference (B.graph c) f) := by
    rw [stable h a]
    exact Submodule.mem_map.mpr ⟨x,k,rfl⟩
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ k d

theorem invariant_equiv (h : B.Coherent c) (T : E ≃ₗ[ℚ] E)
    (a : Rule π (label (B.graph c) T.toLinearMap f)) :
    (space π (difference (B.graph c) f)).map T.toLinearMap =
      space π (difference (B.graph c) f) := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (T.finrank_map_eq _).ge
  rintro _ ⟨x,k,rfl⟩
  exact invariant h a k

theorem dimension (h : B.Coherent c) (T : E ≃ₗ[ℚ] E)
    (a : Rule π (label (B.graph c) T.toLinearMap f)) (z : 0 < n) :
    ∃ L : Submodule ℚ E, L.map T.toLinearMap = L ∧
      (∀ v w, label (B.graph c) T.toLinearMap f v - label (B.graph c) T.toLinearMap f w ∈ L) ∧
      finrank ℚ L + seifertCount π ≤ n+1 :=
  ⟨_,invariant_equiv h T a,differences h a,(flow h f).bound B z⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
