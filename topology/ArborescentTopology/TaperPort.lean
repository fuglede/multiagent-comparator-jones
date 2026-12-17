import ArborescentTopology.TaperBand

/-!
# Extending a torus collar by a half-disk along a chosen annulus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Graph

variable {X : Type} [TopologicalSpace X] {i : Torus → X}
  {a : Band → X} {f : X → X} {b : Bool}

structure Taper (i : Torus → X) (b : Bool) where
  inside : X → X
  add : Layer → X
  embed : IsEmbedding inside
  cont : Continuous add
  span : Spans inside add
  equal : ∀ z w, add z = add w ↔ z.2 = w.2 ∧ depth z = depth w
  joint : ∀ x z, inside x = add z ↔ x = i (belt b z.2) ∧ depth z = 0
  other : ∀ v, inside (i (belt (!b) v)) = i (belt (!b) v)
  top : ∀ v, add (1,v) = i (belt b v)

theorem tapered_joint (p : EndPiece i f a) (b : Bool) :
    Joint i base f (a ∘ squeeze b) := by
  refine ⟨p.joint.left,p.joint.right.comp (squeeze_embedding b),?_⟩
  intro x z
  rw [Function.comp_apply,p.joint.meet]
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨t,h,(squeeze_embedding b).injective (e.trans (squeeze_base b t).symm)⟩
  rintro ⟨t,h,rfl⟩
  exact ⟨t,h,squeeze_base b t⟩

theorem taper_away (p : EndPiece i f a) (b : Bool) (x : X) (z : Layer) :
    f x ≠ a (annex b z) := by
  intro e
  obtain ⟨_,_,u⟩ := (p.joint.meet _ _).mp e
  have t : (1+depth z)/(1+height z.2) = 0 := congrArg (fun w : Band => w.1.val) u
  have k := div_pos (show 0 < 1+depth z by linarith [(depth_bounds z).1])
    (show 0 < 1+height z.2 by linarith [height_nonneg z.2])
  exact k.ne' t

theorem taper [CompactSpace X] [T2Space X] (F : Charts.Collar i) (b : Bool) :
    Nonempty (Taper i b) := by
  obtain ⟨f,a,p⟩ := detach F
  obtain ⟨g,t,h,k⟩ := p.joint.map (tapered_joint p b) p.span
  refine ⟨⟨g,a ∘ annex b,t,p.joint.right.continuous.comp (annex_continuous b),?_,?_,?_,?_,?_⟩⟩
  · intro x
    rcases p.span x with ⟨y,rfl⟩|⟨z,rfl⟩
    · exact .inl ⟨_,h y⟩
    rcases squeeze_span b z with ⟨u,rfl⟩|⟨u,rfl⟩
    · exact .inl ⟨_,k u⟩
    exact .inr ⟨_,rfl⟩
  · intro z w
    exact p.joint.right.injective.eq_iff.trans annex_eq
  · intro x z
    constructor
    · intro u
      rcases p.span x with ⟨y,rfl⟩|⟨w,rfl⟩
      · rw [h] at u
        exact (taper_away p b _ _ u).elim
      rw [k,Function.comp_apply,Function.comp_apply,p.joint.right.injective.eq_iff,
        squeeze_meets] at u
      exact ⟨(congrArg a u.1).trans (p.end_eq _),u.2⟩
    rintro ⟨rfl,u⟩
    rw [← p.end_eq,k,Function.comp_apply,Function.comp_apply,p.joint.right.injective.eq_iff]
    exact squeeze_meets.mpr ⟨rfl,u⟩
  · intro v
    rw [← p.end_eq,k,Function.comp_apply,squeeze_other]
  intro v
  rw [Function.comp_apply,annex_top,p.end_eq]

end Jones.Arborescent.Pillow.Geometry.Direct
