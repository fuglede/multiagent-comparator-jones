import ArborescentTopology.Hemispheres
import ArborescentTopology.Relative

/-!
# Pasting compatible motions on the two balls

The time parameter is part of the continuity proof. A motion fixing
the boundary can be made independently on each ball. More generally
the two boundary actions need only agree.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

def Ambient {X : Type} [TopologicalSpace X] (A B : Set X) : Prop :=
  ∃ H : Isotopy X, (∀ x, H.atTime 0 x = x) ∧ H.atTime 1 '' A = B

namespace Ambient

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B C : Set X}

theorem symm (h : Ambient A B) : Ambient B A := by
  obtain ⟨H, e, rfl⟩ := h
  refine ⟨H.inverse, fun x => (H.atTime 0).symm_apply_eq.mpr (e x).symm, ?_⟩
  change (H.atTime 1).symm '' _ = _
  rw [Set.image_image]
  simp

theorem trans (h : Ambient A B) (k : Ambient B C) : Ambient A C := by
  obtain ⟨H, e, rfl⟩ := h
  obtain ⟨K, d, rfl⟩ := k
  refine ⟨K.compose H, ?_, (Set.image_image (K.atTime 1) (H.atTime 1) A).symm⟩
  intro x
  change K.atTime 0 (H.atTime 0 x) = _
  rw [e, d]

theorem transport (h : Ambient A B) (f : X ≃ₜ Y) : Ambient (f '' A) (f '' B) := by
  obtain ⟨H, e, rfl⟩ := h
  let L : Isotopy Y := {
    atTime := fun t => (f.symm.trans (H.atTime t)).trans f
    forward := f.continuous.comp (H.forward.comp
      (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)))
    backward := f.continuous.comp (H.backward.comp
      (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd))) }
  refine ⟨L, ?_, ?_⟩
  · intro y
    change f (H.atTime 0 (f.symm y)) = y
    rw [e, Homeomorph.apply_symm_apply]
  · change (fun y => f (H.atTime 1 (f.symm y))) '' _ = _
    rw [Set.image_image, Set.image_image]
    simp

end Ambient

namespace Three

def link (A B : Set Ball) : Set Model := (hem false '' A) ∪ (hem true '' B)

def Agree (f : Bool → Ball → Ball) : Prop :=
  ∀ i j p, hem i (f i (Ball.pt 1 p)) = hem j (f j (Ball.pt 1 p))

private def pick := Function.surjInv stitch_onto

def paste (f : Bool → Ball → Ball) (x : Model) : Model :=
  hem (pick x).1 (f (pick x).1 (pick x).2)

theorem paste_hem {f : Bool → Ball → Ball} (h : Agree f) (i : Bool) (x : Ball) :
    paste f (hem i x) = hem i (f i x) := by
  have a : ∀ j y, hem j y = hem i x → hem j (f j y) = hem i (f i x) := by
    intro j y e
    obtain ⟨rfl, rfl | ⟨p, rfl⟩⟩ := hem_eq.mp e
    · rfl
    · exact h _ _ _
  exact a _ _ (Function.rightInverse_surjInv stitch_onto (hem i x))

attribute [local irreducible] hem paste

theorem paste_continuous (f : I → Bool → Ball → Ball)
    (h : ∀ t, Agree (f t)) (c : ∀ i, Continuous (fun z : I × Ball => f z.1 i z.2)) :
    Continuous (fun z : I × Model => paste (f z.1) z.2) := by
  apply stitch_quotient.continuous_lift_prod_right
  have k : Continuous (fun z : Bool × I × Ball => hem z.1 (f z.2.1 z.1 z.2.2)) :=
    continuous_prod_of_discrete_left.mpr (fun i => (hem_continuous i).comp (c i))
  simp only [stitch, paste_hem (h _)]
  exact k.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

def moves (H : Bool → Isotopy Ball) (t : I) (i : Bool) : Ball → Ball := (H i).atTime t
def returns (H : Bool → Isotopy Ball) (t : I) (i : Bool) : Ball → Ball := ((H i).atTime t).symm

def together (H : Bool → Isotopy Ball)
    (h : ∀ t, Agree (moves H t)) (k : ∀ t, Agree (returns H t)) : Isotopy Model where
  atTime t := {
    toFun := paste (moves H t)
    invFun := paste (returns H t)
    left_inv := by
      intro x
      obtain ⟨⟨i, y⟩, rfl⟩ := stitch_onto x
      rw [stitch, paste_hem (h t), paste_hem (k t)]
      exact congrArg (hem i) (((H i).atTime t).symm_apply_apply y)
    right_inv := by
      intro x
      obtain ⟨⟨i, y⟩, rfl⟩ := stitch_onto x
      rw [stitch, paste_hem (k t), paste_hem (h t)]
      exact congrArg (hem i) (((H i).atTime t).apply_symm_apply y)
    continuous_toFun := (paste_continuous _ h (fun i => (H i).forward)).comp
      (continuous_const.prodMk continuous_id)
    continuous_invFun := (paste_continuous _ k (fun i => (H i).backward)).comp
      (continuous_const.prodMk continuous_id) }
  forward := paste_continuous _ h (fun i => (H i).forward)
  backward := paste_continuous _ k (fun i => (H i).backward)

theorem link_motion (H : Bool → Isotopy Ball) (g : I → Boundary ≃ₜ Boundary)
    (start : ∀ i x, (H i).atTime 0 x = x)
    (matchOn : ∀ t i p, (H i).atTime t (Ball.pt 1 p) = Ball.pt 1 (g t p)) (A B : Set Ball) :
    Ambient (link A B) (link ((H false).atTime 1 '' A) ((H true).atTime 1 '' B)) := by
  have h (t) : Agree (moves H t) := by
    intro i j p
    rw [moves, moves, matchOn, matchOn]
    exact hem_eq.mpr ⟨rfl, Or.inr ⟨_, rfl⟩⟩
  have k (t) : Agree (returns H t) := by
    intro i j p
    obtain ⟨q, rfl⟩ := (g t).surjective p
    have d (l) : returns H t l (Ball.pt 1 (g t q)) = Ball.pt 1 q :=
      ((H l).atTime t).symm_apply_eq.mpr (matchOn t l q).symm
    rw [d, d]
    exact hem_eq.mpr ⟨rfl, Or.inr ⟨_, rfl⟩⟩
  refine ⟨together H h k, ?_, ?_⟩
  · intro x
    obtain ⟨⟨i, y⟩, rfl⟩ := stitch_onto x
    change paste (moves H 0) (hem i y) = hem i y
    rw [paste_hem (h 0), moves, start]
  · change paste (moves H 1) '' link A B = _
    simp only [link, Set.image_union, Set.image_image, paste_hem (h 1), moves]

theorem link_relative {A B C D : Set Ball} (a : Ball.Relative A C) (b : Ball.Relative B D) :
    Ambient (link A B) (link C D) := by
  obtain ⟨H, h, p, rfl⟩ := a
  obtain ⟨K, k, q, rfl⟩ := b
  let L : Bool → Isotopy Ball := fun i => if i then K else H
  exact link_motion L (fun _ => .refl _) (by intro i; cases i; exact h; exact k)
    (by intro t i; cases i; exact p t; exact q t) A B

end Three
end Jones.Arborescent.Pillow.Geometry
