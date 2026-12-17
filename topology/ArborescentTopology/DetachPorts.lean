import ArborescentTopology.ProductBranch

/-!
# Separating the two inner boundary tori at an annular sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {i : Torus → X} {j : Torus → Y} {k : Torus → W}
variable {f : X → X} {a : Band → X} {p : X → W} {v : Product → W}

structure EndPiece (i : Torus → X) (f : X → X) (a : Band → X) : Prop where
  joint : Joint i base f a
  span : Spans f a
  end_eq : ∀ t, a (atWall t) = i t

theorem detach [CompactSpace X] [T2Space X] (F : Charts.Collar i) :
    ∃ (f : X → X) (a : Band → X), EndPiece i f a := by
  obtain ⟨S⟩ := strip F
  obtain ⟨f,h,s⟩ := S.cut
  exact ⟨f,_,h,s,fun t => by rw [Function.comp_apply,half_wall,S.wall]⟩

theorem EndPiece.away (h : EndPiece i f a) (x : X) (t : Torus) : f x ≠ i t := by
  intro b
  obtain ⟨_,_,u⟩ := (h.joint.meet x (atWall t)).mp (b.trans (h.end_eq t).symm)
  exact one_ne_zero (congrArg Prod.fst u : (1:I) = 0)

theorem EndPiece.last (h : EndPiece i f a) (z : Band) (t : Torus) :
    a z = i t ↔ z = atWall t := by
  rw [← h.end_eq,h.joint.right.injective.eq_iff]

theorem EndPiece.first (h : EndPiece i f a) (b : Bool) (u : IsEmbedding p)
    (w : IsEmbedding v) (c : ∀ z, v (side b z) = p (a z))
    (d : ∀ x z, p (f x) ≠ v (side (!b) z)) :
    Joint i (inlet b) (p ∘ f) v := by
  refine ⟨u.comp h.joint.left,w,fun x y => ?_⟩
  constructor
  · intro e
    have r : ∃ z, side b z = y := by
      cases b
      · exact (sides_cover y).resolve_right (by rintro ⟨z,rfl⟩;exact d x z e)
      exact (sides_cover y).resolve_left (by rintro ⟨z,rfl⟩;exact d x z e)
    obtain ⟨z,rfl⟩ := r
    rw [c,Function.comp_apply,u.injective.eq_iff,h.joint.meet] at e
    obtain ⟨t,rfl,rfl⟩ := e
    exact ⟨t,rfl,rfl⟩
  rintro ⟨t,rfl,rfl⟩
  change p (f (i t)) = v (side b (base t))
  rw [c,h.joint.touch]

variable {q : Y → W} {g : Y → Y} {b : Band → Y}

theorem middle (h : EndPiece i f a) (m : EndPiece j g b)
    (s : Joint (i ∘ belt true) (j ∘ belt false) p q) :
    Joint annular.bands.l annular.bands.r (p ∘ a) (q ∘ b) := by
  refine ⟨s.left.comp h.joint.right,s.right.comp m.joint.right,fun x y => ?_⟩
  simp only [Function.comp_apply,s.meet,h.last,m.last]
  rfl

end Jones.Arborescent.Pillow.Geometry.Graph
