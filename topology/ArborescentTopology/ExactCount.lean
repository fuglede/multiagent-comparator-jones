import ArborescentTopology.FaceSpan

/-!
# Counting regions from arbitrary prescribed integral differences
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

variable {ι : Type}

variable {α : Type}

variable (T : Ties A α) {f g : Boundary → Angle}

def Ties.Full := ∀ v : α → ℤ, ∃ f, ContinuousOn f A ∧ T.index f = v

theorem Ties.outside [Nonempty α] (h : T.Full) : ∃ q, q ∉ A := by
  by_contra! a
  obtain ⟨f,c,b⟩ := h (fun _ => 1)
  have v : Continuous f := continuousOn_univ.mp (c.mono (fun x _ => a x))
  have := Comparison.boundary_simple
  let z := mark (false,false)
  obtain ⟨u,e⟩ := phase_quotient.surjective (f z)
  obtain ⟨g,⟨_,w⟩,_⟩ := circle_cover.existsUnique_continuousMap_lifts ⟨f,v⟩ z u e
  have t : T.index f = 0 := by
    have d : phase ∘ g = f := w
    rw [← d,T.lifted g.continuous.continuousOn]
  obtain ⟨i⟩ := (inferInstance : Nonempty α)
  exact one_ne_zero (show (1:ℤ) = 0 from congrFun (b.symm.trans t) i)

def Ties.byFace (q : Boundary) :=
  T.onComplement q ∘ Function.surjInv (ConnectedComponents.surjective_coe (α := ↥(Aᶜ)))

theorem Ties.of_face (a : q ∉ A) (p : ↥(Aᶜ)) :
    T.byFace q (ConnectedComponents.mk p) = T.onComplement q p :=
  T.same a (Function.rightInverse_surjInv ConnectedComponents.surjective_coe _)

theorem Ties.all_span (a : q ∉ A) (h : T.Full) :
    Submodule.span ℤ (Set.range (T.byFace q) \ {0}) = ⊤ := by
  rw [Submodule.span_sdiff_singleton_zero]
  have e : Set.range (T.onComplement q) ⊆ Set.range (T.byFace q) := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,T.of_face a p⟩
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨f,c,rfl⟩ := h v
  exact Submodule.span_mono e (T.span a c)

theorem Ties.count [Fintype α] [Nonempty α] (h : T.Full) :
    Nat.card (Faces A) = Fintype.card α + 1 := by
  classical
  obtain ⟨q,a⟩ := T.outside h
  obtain ⟨v,u⟩ := T.faces
  let S := Set.range (T.byFace q)
  have z : (0 : α → ℤ) ∈ S := ⟨_,(T.of_face a ⟨q,a⟩).trans (T.infinity q)⟩
  have b : S.ncard ≤ Nat.card (Faces A) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := T.byFace q))
  have c := (Set.finite_range (T.byFace q)).sdiff (t := {0})
  have := c.fintype
  have k := finrank_span_le_card (R := ℤ) (S \ {0})
  have t : Submodule.span ℤ (S \ {0}) = ⊤ := T.all_span a h
  rw [t,finrank_top,Module.finrank_pi,← Set.ncard_eq_toFinset_card',
    Set.ncard_sdiff_singleton_of_mem z] at k
  have := Fintype.card_pos (α := α)
  omega

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
