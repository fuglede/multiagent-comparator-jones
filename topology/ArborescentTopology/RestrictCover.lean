import ArborescentTopology.CoverComparison

/-!
# Restricting the unique closed cover comparison to one tangle ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three
attribute [local irreducible] Ball.pt Three.hem

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
variable {A : Set Ball} {C : TangleCover X A} {D : TangleCover Y A}

def capped (C : TangleCover X A) := Three.round ∘ (filling_match C standard).map

omit [CompactSpace X] [T2Space X] in
theorem capped_left (x : X) :
    capped C ((filling C standard).left x) = Three.round (hem false (C.map x)) := rfl

omit [T2Space X] in
theorem capped_over (u : (filling C standard).Space) (y : Ball)
    (e : capped C u = Three.round (hem false y)) :
    ∃ x, (filling C standard).left x = u ∧ C.map x = y := by
  obtain ⟨x,rfl⟩ := C.branch.quotient.surjective y
  rw [← capped_left] at e
  rcases ((round_cover C standard).orbit u ((filling C standard).left x)).mp e with h|h
  · exact ⟨x,h.symm,rfl⟩
  exact ⟨C.deck x,h.symm,C.branch.over x⟩

omit [T2Space X] in
theorem restrict_left (f : (filling C standard).Space ≃ₜ (filling D standard).Space)
    (p : capped D ∘ f = capped C)
    (a : ∀ x, f ((filling_match C standard).deck x) = (filling_match D standard).deck (f x)) :
    ∃ e : X ≃ₜ Y, (∀ x, D.map (e x) = C.map x) ∧ ∀ x, e (C.deck x) = D.deck (e x) := by
  have t (x : X) : capped D (f ((filling C standard).left x)) =
      Three.round (hem false (C.map x)) := congrFun p _
  choose g h j using fun x => capped_over _ _ (t x)
  have c : Continuous g := by
    apply (filling D standard).left_embedding.continuous_iff.mpr
    rw [show (filling D standard).left ∘ g = f ∘ (filling C standard).left from funext h]
    exact f.continuous.comp (filling C standard).left_continuous
  have b : Function.Bijective g := by
    constructor
    · intro x y e
      apply (filling C standard).left_inj
      apply f.injective
      rw [← h,← h,e]
    intro y
    let u := f.symm ((filling D standard).left y)
    have w : capped C u = Three.round (hem false (D.map y)) := by
      rw [← p,Function.comp_apply,show f u = _ from f.apply_symm_apply _]
      exact capped_left y
    obtain ⟨x,e,_⟩ := capped_over u _ w
    refine ⟨x,(filling D standard).left_inj ?_⟩
    rw [h,e]
    exact f.apply_symm_apply _
  refine ⟨(Equiv.ofBijective g b).toHomeomorphOfContinuousClosed c c.isClosedMap,j,?_⟩
  intro x
  apply (filling D standard).left_inj
  change (filling D standard).left (g (C.deck x)) = (filling D standard).left (D.deck (g x))
  rw [h,← (filling_match C standard).deck_left,a,← h,Match.deck_left]

theorem over_ball (c : Axial C) (d : Axial D) :
    ∃ e : X ≃ₜ Y, (∀ x, D.map (e x) = C.map x) ∧ ∀ x, e (C.deck x) = D.deck (e x) := by
  obtain ⟨f,p,a⟩ := unique (round_cover C standard) (round_cover D standard)
    (c.close standard_axial) (d.close standard_axial)
  exact restrict_left f p a

end Jones.Arborescent.Pillow.Geometry.Comparison
