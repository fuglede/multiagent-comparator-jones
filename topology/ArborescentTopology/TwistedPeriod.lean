import ArborescentTopology.TwistedTube

/-!
# A nonzero relative mod-two class on the twisted tube
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

namespace Twisted

theorem parity : ∃ f : Angle → ZMod 2,
    Potential (pull (turnCount 1) twiceAround) f ∧ ∀ t, f (t + phase 1) = f t + 1 := by
  let d := pull (turnCount (1:ZMod 2)) twiceAround
  let u := fun t : ℝ => t + t
  have k : Potential (pull d phase) (winding 1 ∘ u) :=
    (winding_potential (1:ZMod 2)).pullback
      (show Continuous u from continuous_id.add continuous_id)
  have e : Exact d := by
    apply exact_down phase_quotient k
    intro x y p
    obtain ⟨m,rfl⟩ := phase_iff.mp p
    have h : u (y + 2*m) = u y + 2*((2*m:ℤ):ℝ) := by
      unfold u
      push_cast
      ring
    rw [Function.comp_apply,Function.comp_apply,h,winding_period,zsmul_eq_mul]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide]
    simp
  obtain ⟨f,w⟩ := e
  refine ⟨f,w,?_⟩
  intro t
  obtain ⟨s,rfl⟩ := phase_quotient.surjective t
  have q := (w.pullback phase_quotient.continuous).unique k s (s+1)
  have g : u (s+1) = u s + 2*((1:ℤ):ℝ) := by simp [u];ring
  simp only [Function.comp_apply,g,winding_period,one_zsmul,add_sub_cancel_left] at q
  exact sub_eq_iff_eq_add'.mp q

theorem obstruction : ¬ Detects port := by
  obtain ⟨f,w,h⟩ := parity
  intro u
  let c := pull (turnCount (1:ZMod 2)) around
  have t : Potential (pull c project) (f ∘ fun z : Band => z.2.1) :=
    w.pullback continuous_snd.fst
  have a : Exact (pull c port) := ⟨_,t.pullback base_embedding.continuous⟩
  obtain ⟨v,j⟩ := u ((turn_closed _).pullback around_continuous) a
  let z := base 0
  have k := t.unique (j.pullback project_continuous) z (glide z)
  have e : project (glide z) = project z := project_eq.mpr (.inr rfl)
  simp only [Function.comp_apply,e,sub_self] at k
  change f (z.2.1 + phase 1) - f z.2.1 = 0 at k
  rw [h,add_sub_cancel_left] at k
  exact one_ne_zero k

end Twisted

end Jones.Arborescent.Pillow.Geometry.Graph
