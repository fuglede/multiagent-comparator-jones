import ArborescentTopology.UnrolledExact

/-!
# Decomposing the infinite cyclic cover by closed embeddings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y Z T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace T]

/-- An inclusion preserving the integer labels of every fiber. -/
def includeOver (c : Cochain X ℤ) (d : Cochain Y ℤ) (f : X → Y) (p : Sheet c) : Sheet d :=
  ⟨f p.base,p.label⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem include_move (c : Cochain X ℤ) (d : Cochain Y ℤ) (f : X → Y) (m : ℤ) (p : Sheet c) :
    includeOver c d f (move m p) = move m (includeOver c d f p) := rfl

theorem include_closed {c : Cochain X ℤ} {d : Cochain Y ℤ} {f : X → Y}
    (j : IsClosedEmbedding f) (e : c = pull d f) :
    IsClosedEmbedding (includeOver c d f) := by
  subst c
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · apply continuous_def.mpr
    intro U o p u
    exact j.continuous.continuousAt.eventually (o (includeOver _ _ f p) u)
  · rintro ⟨x,n⟩ ⟨y,m⟩ a
    obtain ⟨u,rfl⟩ := Sheet.mk.inj a
    obtain rfl : x = y := j.injective u
    rfl
  intro U o
  apply isOpen_compl_iff.mp
  intro p h
  have v : ∀ x, f x = p.base → ∀ᶠ u in 𝓝 x,
      (⟨u,p.label+d p.base (f u)⟩ : Sheet (pull d f)) ∉ U := by
    intro x u
    have t : (⟨x,p.label⟩ : Sheet (pull d f)) ∉ U :=
      fun g => h ⟨_,g,by simp [includeOver,u]⟩
    rw [← u]
    exact o.isOpen_compl _ t
  filter_upwards [nearby j.isClosedMap v] with y a
  rintro ⟨⟨x,m⟩,b,r⟩
  obtain ⟨t,k⟩ := Sheet.mk.inj r
  change f x = y at t
  change m = p.label + d p.base y at k
  subst m y
  exact a x rfl b

/-- This records the actual total space, which need not be compact.
The four named maps are closed embeddings. -/
structure UnionSquare (Z X Y T : Type) [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace T] where
  l : Z → X
  r : Z → Y
  left : X → T
  right : Y → T
  a : IsClosedEmbedding l
  b : IsClosedEmbedding r
  L : IsClosedEmbedding left
  R : IsClosedEmbedding right
  sides : ∀ t, (∃ x, left x = t) ∨ ∃ y, right y = t
  meet : ∀ {x y}, left x = right y ↔ ∃ z, x = l z ∧ y = r z

theorem UnionSquare.seam (Q : UnionSquare Z X Y T) (z : Z) : Q.left (Q.l z) = Q.right (Q.r z) :=
  Q.meet.mpr ⟨z,rfl,rfl⟩

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y]

def lifted (P : Ports Z X Y) (c : Cochain P.Space ℤ) :
    UnionSquare (Sheet (pull (pull c P.left) P.l)) (Sheet (pull c P.left))
      (Sheet (pull c P.right)) (Sheet c) where
  l := includeOver _ _ P.l
  r := includeOver _ _ P.r
  left := includeOver _ _ P.left
  right := includeOver _ _ P.right
  a := include_closed (P.a.continuous.isClosedEmbedding P.a.injective) rfl
  b := include_closed (P.b.continuous.isClosedEmbedding P.b.injective) (overlap P c)
  L := include_closed (P.left_continuous.isClosedEmbedding P.left_inj) rfl
  R := include_closed (P.right_continuous.isClosedEmbedding P.right_inj) rfl
  sides := by
    rintro ⟨t,m⟩
    rcases P.sides t with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact .inl ⟨⟨x,m⟩,rfl⟩
    exact .inr ⟨⟨y,m⟩,rfl⟩
  meet := by
    rintro ⟨x,m⟩ ⟨y,n⟩
    constructor
    · intro e
      obtain ⟨u,rfl⟩ := Sheet.mk.inj e
      obtain ⟨z,rfl,rfl⟩ := P.meet.mp u
      exact ⟨⟨z,m⟩,rfl,rfl⟩
    rintro ⟨⟨z,t⟩,a,b⟩
    obtain ⟨rfl,rfl⟩ := Sheet.mk.inj a
    obtain ⟨rfl,rfl⟩ := Sheet.mk.inj b
    simp [includeOver,P.seam]

end Jones.Arborescent.Pillow.Geometry.Alexander
