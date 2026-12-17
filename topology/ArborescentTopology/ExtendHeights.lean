import ArborescentTopology.HeightCaps

/-!
# Separating the upper and lower portions of a compact projected curve
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree} {n : ℕ}

namespace GraphHeight

/-- Bounded extension from a compact set of projected points. -/
theorem extend {X : Type} [TopologicalSpace X] [CompactSpace X]
    {j : X → Space} (a : IsClosedEmbedding j) {v : X → ℝ} (t : Continuous v) :
    ∃ g : GraphHeight, ∀ x, g.val (j x) = v x := by
  let f : C(X,ℝ) := ⟨v,t⟩
  obtain ⟨m,k⟩ := (isCompact_range f.continuous).bddAbove_image continuous_abs.continuousOn
  have w (x : X) : f x ∈ Set.Icc (-(|m|)) |m| :=
    abs_le.mp ((k ⟨_,Set.mem_range_self x,rfl⟩).trans (le_abs_self _))
  obtain ⟨g,b,u⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding w
    ⟨0,neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩ a
  exact ⟨⟨g,g.continuous,⟨_,fun p => abs_le.mpr (b p)⟩⟩,congrFun u⟩

theorem interpolate (h : Projection K n) {A : Set RoundThree} (c : IsCompact A)
    (b : A ⊆ K) (i : Set.InjOn view A) :
    ∃ g : GraphHeight, ∀ x ∈ A, g.val (view x) = altitude x := by
  have := isCompact_iff_compactSpace.mp c
  have v := continuousOn_iff_continuous_domRestrict.mp (h.view_cont.mono b)
  have f := continuousOn_iff_continuous_domRestrict.mp (h.altitude_cont.mono b)
  obtain ⟨g,t⟩ := extend (v.isClosedEmbedding
    (fun x y e => Subtype.ext (i x.prop y.prop e))) f
  exact ⟨g,fun x k => t ⟨x,k⟩⟩

def lesser (a b : GraphHeight) : GraphHeight where
  val x := min (a.val x) (b.val x)
  cont := a.cont.min b.cont
  bound := by
    obtain ⟨m,p⟩ := a.bound
    obtain ⟨n,q⟩ := b.bound
    refine ⟨max m n,fun x => ?_⟩
    rcases le_total (a.val x) (b.val x) with l|l
    · rw [min_eq_left l];exact (p _).trans (le_max_left _ _)
    rw [min_eq_right l];exact (q _).trans (le_max_right _ _)

/-- The upper graph can be made strictly higher than the lower graph
on every lower-only point. Distance to the upper projection supplies
the separation away from double points. -/
theorem raise {U V : Set Space} (u : IsCompact U) (v : IsCompact V) (w : U.Nonempty)
    {a b : GraphHeight} (d : ∀ x ∈ U ∩ V, b.val x ≤ a.val x) :
    ∃ g : GraphHeight, Set.EqOn g.val a.val U ∧
      (∀ x ∈ V, b.val x ≤ g.val x) ∧ (∀ x ∈ V, g.val x = b.val x → x ∈ U) := by
  classical
  let f (x) := max (a.val x) (b.val x) + Metric.infDist x U
  have c : Continuous f := (a.cont.max b.cont).add (Metric.continuous_infDist_pt _)
  let t := U.piecewise a.val f
  have l : Set.EqOn t a.val U := U.piecewise_eqOn _ _
  have j : Set.EqOn t f V := by
    intro x h
    by_cases m : x ∈ U
    · rw [l m]
      simp only [f,max_eq_left (d x ⟨m,h⟩),Metric.infDist_zero_of_mem m,add_zero]
    exact U.piecewise_eq_of_notMem _ _ m
  have k := (a.cont.continuousOn.congr l).union_of_isClosed (c.continuousOn.congr j)
    u.isClosed v.isClosed
  have := isCompact_iff_compactSpace.mp (u.union v)
  obtain ⟨g,e⟩ := extend (u.union v).isClosed.isClosedEmbedding_subtypeVal
    (continuousOn_iff_continuous_domRestrict.mp k)
  have s (x) (y : x ∈ V) : g.val x = f x := (e ⟨x,Or.inr y⟩).trans (j y)
  refine ⟨g,fun x y => (e ⟨x,Or.inl y⟩).trans (l y),?_,?_⟩
  · intro x y
    rw [s x y]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right Metric.infDist_nonneg)
  intro x y r
  by_contra z
  have h := (Metric.infDist_pos_iff_notMem_closure w).mp
    (show x ∉ _root_.closure U by rwa [u.isClosed.closure_eq])
  rw [s x y] at r
  exact ((le_max_right _ _).trans_lt (lt_add_of_pos_right _ h)).ne r.symm

end GraphHeight

end Jones.Arborescent.Pillow.Geometry.Screen
