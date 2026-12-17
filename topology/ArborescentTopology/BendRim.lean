import ArborescentTopology.BendGlue

/-!
# Prescribe endpoint and overpass heights in the middle slab
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

def upper (s : Fin n → Bool) (k : Visit n) := s k.1 ^^ k.2

theorem signs {ι : Type} [Finite ι] {j : ι → Angle}
    (p : Function.Injective j) (v : ι → Bool) :
    ∃ h : Angle → ℝ, Continuous h ∧ (∀ a, |h a| ≤ 1) ∧ ∀ i, h (j i) = sign (v i) := by
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let f : C(ι,ℝ) := ⟨sign ∘ v,continuous_of_discreteTopology⟩
  have b (i) : f i ∈ Icc (-1:ℝ) 1 := by
    change sign (v i) ∈ _
    cases v i <;> norm_num [sign]
  obtain ⟨g,b,u⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding b
    ⟨0,by norm_num⟩ (continuous_of_discreteTopology.isClosedEmbedding p)
  exact ⟨g,g.continuous,fun a => abs_le.mpr (b a),fun i => congrFun u i⟩

theorem Windows.endpoints (w : Windows z m d) (p : Function.Injective m) :
    Function.Injective (Sum.elim m (fun k => branch z k d)) := by
  have q : d ∈ Icc 0 d := ⟨w.pos.le,le_rfl⟩
  rintro (i|b) (j|c) e
  · exact congrArg Sum.inl (p e)
  · exact (w.pos.ne' (w.only_center (k:=c) (j:=i) q e.symm)).elim
  · exact (w.pos.ne' (w.only_center (k:=b) (j:=j) q e)).elim
  exact congrArg Sum.inr ((w.identify (k:=b) (l:=c) q q e).2.2.resolve_left w.pos.ne')

theorem Windows.rim [Finite α] (w : Windows z m d) (p : Function.Injective m)
    (s : Fin n → Bool) (o : α → Bool) :
    ∃ h : Angle → ℝ, Continuous h ∧ (∀ a, |h a| ≤ 1) ∧
      (∀ j, h (m j) = sign (upper s j)) ∧ ∀ k, h (branch z k d) = sign (o k.1) := by
  obtain ⟨h,c,b,t⟩ := signs (w.endpoints p) (Sum.elim (upper s) (o ∘ Prod.fst))
  exact ⟨h,c,b,fun j => t (.inl j),fun k => t (.inr k)⟩

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
