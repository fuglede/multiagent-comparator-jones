import ArborescentTopology.StackedTracks

/-!
# Reading a concatenation as a sum and its closure as a numerator
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} {f g : I → N → Plane}

def openBraid (a : I → N → Plane) := strand (pattern a)

def closedBraid (a : I → N → Plane) := braid (pattern a)

theorem open_range (f : I → N → Plane) : openBraid f =
    {x | ∃ t i, slice t (diskPoint (f t i)) = x} := pattern_draw _ _

theorem closed_range (f : I → N → Plane) : closedBraid f =
    {x | ∃ t i, page t (diskPoint (f t i)) = x} := pattern_draw _ _

theorem stack_open (e : f 1 = g 0) : openBraid (stack f g) = SumBall.join (openBraid f) (openBraid g) := by
  ext x
  rw [SumBall.join,open_range,open_range,open_range]
  constructor
  · rintro ⟨t,i,rfl⟩
    obtain ⟨b,t,rfl⟩ := scale_onto t
    rw [stack_scale e]
    cases b
    · exact .inl ⟨_,⟨t,i,rfl⟩,embed_slice ..⟩
    exact .inr ⟨_,⟨t,i,rfl⟩,embed_slice ..⟩
  rintro (⟨_,⟨t,i,rfl⟩,rfl⟩|⟨_,⟨t,i,rfl⟩,rfl⟩)
  · exact ⟨SumBall.scale false t,i,by rw [stack_scale e,embed_slice];rfl⟩
  exact ⟨SumBall.scale true t,i,by rw [stack_scale e,embed_slice];rfl⟩

theorem stack_closed (e : f 1 = g 0) :
    closedBraid (stack f g) = numerator (openBraid f) (openBraid g) := by
  have v (A B : Set Ball) :
      numerator A B = SumBall.side false '' A ∪ SumBall.side true '' B := by
    rw [numerator,Three.link,Set.image_image]
    rfl
  ext x
  rw [v,closed_range,open_range,open_range]
  constructor
  · rintro ⟨t,i,rfl⟩
    obtain ⟨b,t,rfl⟩ := scale_onto t
    rw [stack_scale e,page_scale]
    cases b
    · exact .inl ⟨_,⟨t,i,rfl⟩,rfl⟩
    exact .inr ⟨_,⟨t,i,rfl⟩,rfl⟩
  rintro (⟨_,⟨t,i,rfl⟩,rfl⟩|⟨_,⟨t,i,rfl⟩,rfl⟩)
  · exact ⟨SumBall.scale false t,i,by rw [stack_scale e,page_scale];rfl⟩
  exact ⟨SumBall.scale true t,i,by rw [stack_scale e,page_scale];rfl⟩

def reorder (e : Equiv.Perm N) (f : I → N → Plane) := fun t => f t ∘ e

theorem pattern_reorder (e : Equiv.Perm N) (f : I → N → Plane) :
    pattern (reorder e f) = pattern f := by
  funext t
  ext p
  exact (e.surjective.exists (p := fun i => inside (f t i) = p)).symm

theorem reorder_open (e : Equiv.Perm N) (f : I → N → Plane) :
    openBraid (reorder e f) = openBraid f := by rw [openBraid,pattern_reorder,openBraid]

theorem Guided.reorder (a : Guided f g) (e : Equiv.Perm N) :
    Guided (Weave.reorder e f) (Weave.reorder e g) := by
  obtain ⟨h,p⟩ := a
  exact ⟨fun t => h t ∘ e,fun i => p.left (e i),fun i => p.right (e i),fun i => p.cont (e i),
    fun t _ _ n => p.over t _ _ (e.injective.ne n),
    fun t _ _ n => p.final t _ _ (e.injective.ne n),
    fun t _ _ n => p.distinct t _ _ (e.injective.ne n),
    by rw [p.zero];rfl,by rw [p.one];rfl⟩

end Jones.Arborescent.Pillow.Geometry.Weave
