import ArborescentTopology.PortCylinder

/-!
# Reduction of a system of torus cuts in the presence of vanishing first homology
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

/-- A decomposition read towards the free boundary. A cycle can be
specified directly by a torus whose cut space is connected. The free
boundary in that case must lift to the cut space. -/
inductive Decomposed : {X : Type} → [TopologicalSpace X] → (Torus → X) → Prop
  | disk : Decomposed wall
  | twisted : Decomposed Twisted.port
  | copy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      {i : Torus → X} {j : Torus → Y} (e : X ≃ₜ Y)
      (h : ∀ t, e (i t) = j t) : Decomposed i → Decomposed j
  | change {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {i : Torus → X} (e : Torus ≃ₜ Torus) (h : AffineClass 1 e) :
      Decomposed i → Decomposed (i ∘ e)
  | pants {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]
      {i : Torus → X} {j : Torus → Y} {k : Torus → W}
      {f : X → W} {g : Y → W} {v : Product → W}
      (c : Junction i j k f g v) : Decomposed i → Decomposed j → Decomposed k
  | cylinder {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
      [CompactSpace X] [T2Space X] [T2Space W]
      {i : Torus → X} {k : Torus → W} {f : X → W} {v : Band → W}
      (j : Joint i base f v) (s : Spans f v) (a : ∀ t, v (atWall t) = k t) :
      Decomposed i → Decomposed k
  | cycle {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
      [CompactSpace X] [T2Space X] [ConnectedSpace X]
      {l r : Torus → X} {f : X → W} (c : Cut f l r)
      {i : Torus → X} (t : Continuous i) (a : IsEmbedding (f ∘ i)) :
      Decomposed (f ∘ i)

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {i : Torus → X}

theorem Decomposed.embedding (d : Decomposed i) : IsEmbedding i := by
  induction d with
  | disk => exact standard.embedding
  | twisted => exact Twisted.port_embedding
  | copy e h _ p => rw [← funext h];exact e.isEmbedding.comp p
  | change e _ _ p => exact p.comp e.isEmbedding
  | pants c _ _ _ _ => rw [← funext c.result];exact c.left.right.comp outlet_embedding
  | cylinder j _ a _ _ => rw [← funext a];exact j.right.comp atWall_embedding
  | cycle _ _ a => exact a

theorem Decomposed.tree (d : Decomposed i) (h : Detects i) : Tree i := by
  induction d with
  | disk => exact .disk
  | twisted => exact (Twisted.obstruction h).elim
  | copy e t _ p => exact .copy e t (p (h.transport e t))
  | change e a _ p => exact (p (h.change e.continuous)).change_class a
  | pants c _ _ p q =>
    obtain ⟨l,r⟩ := c.detects h
    exact .pants c (p l) (q r)
  | cylinder j s a _ p => exact (p (cylinder_detects j s a h)).cylinder j s a
  | cycle c t _ => exact (c.remaining t (fun _ => rfl) h).elim

/-- Either a nonseparating cut, or two decomposed sides of a last gluing. -/
inductive CutSystem (W : Type) [TopologicalSpace W] : Prop
  | cycle {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
      {l r : Torus → X} {f : X → W} (c : Cut f l r) : CutSystem W
  | glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
      {i : Torus → X} {j : Torus → Y} (a : Decomposed i) (b : Decomposed j)
      (e : Torus ≃ₜ Torus) (h : AffineClass (-1) e)
      {f : X → W} {q : Y → W} (s : Joint i (j ∘ e) f q) (t : Spans f q) : CutSystem W

theorem CutSystem.tree [T2Space W] (d : CutSystem W) (u : Vanishing W) :
    ClosedTree W := by
  cases d with
  | cycle c =>
    obtain ⟨_,h,t⟩ := c.nonzero
    exact (t (u h)).elim
  | @glue _ _ _ _ _ _ _ _ i j a b e h _ _ s t =>
    have g' := b.embedding.comp e.isEmbedding
    have l : Detects i := s.detects t a.embedding g' u
    have r : Detects (j ∘ e) := s.symm.detects t.symm g' a.embedding u
    obtain ⟨H,g,v,z,k,rfl⟩ := h
    have b' : Detects j := by
      intro G _ c w d
      apply r w
      exact d.pullback (H.atTime 1).continuous
    exact affine_isotopy (a.tree l) (b.tree b') H g z v k s t

theorem CutSystem.reduce (d : CutSystem W) (m : ClosedThree W)
    (w : W) (a : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    ClosedTree W := by
  have := m.separated
  exact d.tree (vanishing m w a)

end Jones.Arborescent.Pillow.Geometry.Graph
