import ArborescentTopology.ExactCount

/-!
# Prescribing all winding coordinates for disjoint ties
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

theorem Ties.factors {u : I → Angle} (a : Continuous u)
    (b : ∀ i, u (T.l i) = u (T.r i)) :
    ∃ f : Boundary → Angle, ContinuousOn f A ∧ ∀ t, f (T.run t) = u t := by
  classical
  have v := IsQuotientMap.of_surjective_continuous Set.rangeFactorization_surjective
    T.cont.rangeFactorization
  have e (x y) (m : T.run x = T.run y) : u x = u y :=
    vector_inj (Prod.ext
      (T.enough (fun t => (vector (u t)).1) (fun i => by rw [b]) _ _ m)
      (T.enough (fun t => (vector (u t)).2) (fun i => by rw [b]) _ _ m))
  obtain ⟨g,c,h⟩ := Graph.factor v a fun x y m => e x y (congrArg Subtype.val m)
  let f (z) := if k : z ∈ Set.range T.run then g ⟨z,k⟩ else 0
  have q : ContinuousOn f (Set.range T.run) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have d : (Set.range T.run).domRestrict f = g := by
      funext z
      exact dite_eq_left z.prop
    exact d.symm ▸ c
  exact ⟨f,q.mono T.covers.symm.subset,fun t =>
    (dite_eq_left (Set.mem_range_self t)).trans (h t)⟩

/-- All marked parameter values are distinct. -/
structure Ties.Free : Prop where
  left : Function.Injective T.l
  right : Function.Injective T.r
  disjoint : ∀ i j, T.l i ≠ T.r j

theorem Ties.full [Finite α] (h : T.Free) : T.Full := by
  classical
  let : TopologicalSpace (α ⊕ α) := ⊥
  let : DiscreteTopology (α ⊕ α) := ⟨rfl⟩
  let p := Sum.elim T.l T.r
  have b : Function.Injective p := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (h.left e)
    · exact (h.disjoint i j e).elim
    · exact (h.disjoint j i e.symm).elim
    exact congrArg Sum.inr (h.right e)
  intro v
  let a := Sum.elim (fun i => 2 * (v i : ℝ)) (fun _ : α => 0)
  obtain ⟨u,m⟩ := ContinuousMap.exists_extension
    ((continuous_of_discreteTopology (f := p)).isClosedEmbedding b)
    (⟨a,continuous_of_discreteTopology⟩ : C(α ⊕ α,ℝ))
  have d (i) : u (T.l i) = u (T.r i) + 2 * v i := by
    have z : u (T.r i) = 0 := DFunLike.congr_fun m (.inr i)
    rw [z,zero_add]
    exact DFunLike.congr_fun m (.inl i)
  obtain ⟨f,c,t⟩ := T.factors (phase_quotient.continuous.comp u.continuous)
    (fun i => phase_iff.mpr ⟨v i,d i⟩)
  exact ⟨_,c,T.computation c u.continuous (fun i => (t i).symm) d⟩

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
