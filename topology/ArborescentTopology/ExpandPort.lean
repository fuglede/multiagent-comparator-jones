import ArborescentTopology.CutStrip

/-!
# Absorbing a torus cylinder into a collared piece
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
variable {i : Torus → X} {f : X → W} {r : Band → W}

structure Extended (i : Torus → X) (f : X → W) (r : Band → W) (g : X → W) : Prop where
  embed : IsEmbedding g
  wall : ∀ t, g (i t) = r (atWall t)
  image : ∀ w, (∃ x, g x = w) ↔ (∃ x, f x = w) ∨ ∃ z, r z = w

variable [CompactSpace X] [T2Space X] [T2Space W]

theorem extend (a : Charts.Collar i) (j : Joint i base f r) :
    ∃ g : X → W, Extended i f r g := by
  obtain ⟨S⟩ := strip a
  obtain ⟨d,k,s⟩ := S.cut
  obtain ⟨g,b,h,l⟩ := k.map j s
  refine ⟨g,b,?_,?_⟩
  · intro t
    have e := l (atWall t)
    rw [Function.comp_apply,half_wall,S.wall] at e
    exact e
  intro w
  constructor
  · rintro ⟨x,rfl⟩
    rcases s x with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact .inl ⟨_,(h u).symm⟩
    exact .inr ⟨_,(l v).symm⟩
  rintro (⟨x,rfl⟩|⟨z,rfl⟩)
  · exact ⟨_,h x⟩
  exact ⟨_,l z⟩

def side (i : Bool) (x : Band) : Product :=
  product (if i then annular.bands.right x else annular.bands.left x)

theorem side_embedding (i : Bool) : IsEmbedding (side i) := by
  cases i
  · exact product.isEmbedding.comp annular.bands.left_embedding
  exact product.isEmbedding.comp annular.bands.right_embedding

theorem side_joint :
    Joint annular.bands.l annular.bands.r (side false) (side true) := by
  refine ⟨side_embedding _,side_embedding _,fun x y => ?_⟩
  exact product.injective.eq_iff.trans annular.bands.meet

theorem sides_cover : Spans (side false) (side true) := by
  intro w
  obtain ⟨v,rfl⟩ := product.surjective w
  rcases annular.bands.sides v with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact .inl ⟨x,rfl⟩
  exact .inr ⟨x,rfl⟩

theorem side_other (i : Bool) (x : Band) (t : Torus) : side i x ≠ inlet (!i) t := by
  intro e
  cases i
  · obtain ⟨z,_,k⟩ := (side_joint.meet x (base t)).mp e
    exact zero_ne_one (congrArg Prod.fst k : (0:I) = 1)
  obtain ⟨z,k,_⟩ := (side_joint.meet (base t) x).mp e.symm
  exact zero_ne_one (congrArg Prod.fst k : (0:I) = 1)

variable {j : Bool} {v : Product → W}

omit [CompactSpace X] [T2Space X] [T2Space W] in
theorem flank (k : Joint i (inlet j) f v) : Joint i base f (v ∘ side j) := by
  refine ⟨k.left,k.right.comp (side_embedding _),fun x y => ?_⟩
  rw [Function.comp_apply,k.meet]
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨t,h,(side_embedding j).injective e⟩
  rintro ⟨t,h,rfl⟩
  exact ⟨t,h,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Graph
