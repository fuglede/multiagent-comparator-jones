import ArborescentTopology.TwistedPeriod

/-!
# Pulling an obstruction from the capped base of a fibred piece
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {q : X → B}
variable {G : Type} [AddCommGroup G] {c : Cochain B G}

theorem constant_on_fiber (h : Closed c) {u : X → G} (t : Potential (pull c q) u)
    (k : ∀ b, IsPreconnected (q ⁻¹' {b})) {x y : X} (e : q x = q y) : u x = u y := by
  let S := q ⁻¹' {q y}
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (k _)
  have a : Potential (pull (pull c q) (Subtype.val : S → X)) (u ∘ Subtype.val) :=
    t.pullback continuous_subtype_val
  have b : Potential (pull (pull c q) (Subtype.val : S → X)) 0 := by
    intro v
    refine Eventually.of_forall fun w => ?_
    have m : q v.val = q y := v.prop
    have n : q w.val = q y := w.prop
    simp [pull,m,n,h.diagonal]
  have z := a.unique b ⟨y,rfl⟩ ⟨x,e⟩
  simpa [sub_eq_zero] using z

theorem descend (h : Closed c) (a : Exact (pull c q)) (p : IsClosedMap q)
    (s : Function.Surjective q) (k : ∀ b, IsPreconnected (q ⁻¹' {b})) : Exact c := by
  obtain ⟨u,t⟩ := a
  let v := u ∘ Function.surjInv s
  have w (x) : v (q x) = u x := constant_on_fiber h t k (Function.rightInverse_surjInv s _)
  refine ⟨v,fun b => ?_⟩
  have j (x) (e : q x = b) : ∀ᶠ y in 𝓝 x, c b (q y) = v (q y) - v b := by
    subst b
    filter_upwards [t x] with y r
    rw [w,w]
    exact r
  filter_upwards [nearby p j] with y r
  obtain ⟨z,rfl⟩ := s y
  exact r z rfl

/-- An exceptional fibre can be any connected fibre. A capped boundary
component is represented by collapsing its full torus to one point. -/
structure Projection (q : X → B) : Prop where
  continuous : Continuous q
  onto : Function.Surjective q
  fibers : ∀ b, IsPreconnected (q ⁻¹' {b})

variable [CompactSpace X] [T2Space B]

theorem Projection.exact (p : Projection q) (h : Closed c) :
    Exact (pull c q) ↔ Exact c :=
  ⟨fun a => descend h a p.continuous.isClosedMap p.onto p.fibers,
    fun a => a.pullback p.continuous⟩

theorem Projection.vanishing (p : Projection q) (h : Vanishing X) : Vanishing B :=
  fun t => (p.exact t).mp (h (t.pullback p.continuous))

theorem Projection.capped (p : Projection q) {i : Torus → X} {b : B}
    (e : ∀ z, q (i z) = b) (d : Detects i) : Vanishing B := by
  intro G _ c h
  apply (p.exact h).mp
  apply d (h.pullback p.continuous)
  exact ⟨0,fun _ => Eventually.of_forall fun _ => by simp [pull,e,h.diagonal]⟩

theorem circle_nonzero : ¬Vanishing Angle := by
  intro k
  obtain ⟨u,t⟩ := k (turn_closed (1 : ℤ))
  have a := (winding_potential (1:ℤ)).unique
    (t.pullback phase_quotient.continuous) 0 2
  have e : phase 2 = phase 0 := phase_iff.mpr ⟨1,by norm_num⟩
  norm_num [Function.comp_apply,e,winding] at a

theorem torus_nonzero : ¬Vanishing Torus := by
  intro k
  apply circle_nonzero
  intro G _ c h
  exact (k (h.pullback (continuous_fst (Y:=Angle)))).pullback
    (continuous_id.prodMk (continuous_const (y:=(0:Angle))))

end Jones.Arborescent.Pillow.Geometry.Graph
