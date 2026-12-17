import ArborescentTopology.PortCover

/-!
# Realizing trees of products with integral affine gluing maps
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

/-- A tree of disk and pants products with one torus left free.
The inner torus charts use the disk coordinates of the holes, so
the change of basis at an incoming edge has determinant one. -/
inductive Tree : {X : Type} → [TopologicalSpace X] → (Torus → X) → Prop
  | disk : Tree wall
  | copy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      {i : Torus → X} {j : Torus → Y} (e : X ≃ₜ Y)
      (h : ∀ t, e (i t) = j t) : Tree i → Tree j
  | mark {X : Type} [TopologicalSpace X] {i : Torus → X}
      (g : M.Marking) (h : g.linearPart.det = 1) : Tree i → Tree (i ∘ lift g)
  | pants {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]
      {i : Torus → X} {j : Torus → Y} {k : Torus → W}
      {f : X → W} {g : Y → W} {v : Product → W}
      (c : Junction i j k f g v) : Tree i → Tree j → Tree k

/-- Cut a closed tree across any one of its full torus gluings. -/
inductive ClosedTree (W : Type) [TopologicalSpace W] : Prop
  | glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
      {i : Torus → X} {j : Torus → Y} (a : Tree i) (b : Tree j)
      (g : M.Marking) (h : g.linearPart.det = -1)
      {f : X → W} {q : Y → W} (s : Joint i (j ∘ lift g) f q) (t : Spans f q) :
      ClosedTree W

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {i : Torus → X} {j : Torus → Y}

theorem Tree.covered (h : Tree i) : Covered i := by
  induction h with
  | disk => exact solid
  | copy e h _ p => exact p.transport e h
  | mark g h _ p => exact p.mark g h
  | pants c _ _ p q => exact junction p q c

theorem reverse_chart (g : M.Marking) (h : g.linearPart.det = -1) :
    ∃ k : M.Marking, k.linearPart.det = 1 ∧ lift g = lift k ∘ seam := by
  refine ⟨compose g Geometry.reflection,?_,?_⟩
  · change (g.linearPart.mul Geometry.reflection.linearPart).det = 1
    rw [M.det_mul,h]
    decide
  funext t
  change lift g t = lift (compose g Geometry.reflection) (seam t)
  rw [← lift_comp]
  exact congrArg (lift g) (seam.symm_apply_apply t).symm

def Realized (W : Type) [TopologicalSpace W] :=
  ∃ (K : Set Three.RoundThree) (_ : Diagram.Presentation K)
    (p : W → Three.RoundThree) (τ : W → W), BranchMap p τ K ∧ Standard τ

theorem close [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]
    (a : Covered i) (b : Covered j)
    {f : X → W} {q : Y → W} (s : Joint i (j ∘ seam) f q) (t : Spans f q) :
    Realized W := by
  obtain ⟨x,A,C,u,m,rfl⟩ := a
  obtain ⟨y,B,D,v,n,rfl⟩ := b
  obtain ⟨e,_,_⟩ := (ports (filling C D)).equivalence s (filling C D).sides t
  obtain ⟨P,_⟩ := Diagram.draw_presentation u v
  exact ⟨_,P,_,_,transfer e (round_cover C D),standard_move e (m.close n)⟩

theorem realize [T2Space W] (d : ClosedTree W) : Realized W := by
  cases d with
  | glue a b g h s t =>
    obtain ⟨k,u,v⟩ := reverse_chart g h
    rw [v] at s
    exact close a.covered (b.covered.mark k u) s t

end Jones.Arborescent.Pillow.Geometry.Graph
