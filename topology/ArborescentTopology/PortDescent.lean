import ArborescentTopology.PortPeriods

/-!
# Injectivity of period restriction descends along a product decomposition
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {i : Torus → X} {j : Torus → Y} {k : Torus → W}
variable {f : X → W} {g : Y → W} {v : Product → W}

theorem Joint.embedding (a : Joint i j f g) (b : IsEmbedding j) : IsEmbedding i := by
  have t : IsEmbedding (f ∘ i) := by
    rw [show f ∘ i = g ∘ j from funext a.touch]
    exact a.right.comp b
  exact IsEmbedding.of_comp (a.left.continuous_iff.mpr t.continuous) a.left.continuous t

theorem Cut.remaining [NormalSpace X] [T2Space X] [PreconnectedSpace X] {l r : Torus → X}
    (d : Cut f l r) (u : Continuous i) (z : ∀ t, f (i t) = k t) :
    ¬ Detects k := by
  obtain ⟨p,q,a,b,e,h,m⟩ := d.turn
  intro t
  have n : Potential (pull (turnCount (1:ℤ)) (q ∘ f)) (winding 1 ∘ p) := by
    rw [e]
    exact (winding_potential (1:ℤ)).pullback a
  have w : Exact (pull (pull (turnCount (1:ℤ)) q) k) := by
    rw [← show f ∘ i = k from funext z]
    exact ⟨_,n.pullback u⟩
  obtain ⟨s,j⟩ := t ((turn_closed _).pullback b) w
  have y := n.unique (j.pullback d.quotient.continuous) (l 0) (r 0)
  have o : f (l 0) = f (r 0) := (d.fibers _ _).mpr (.inr (.inl ⟨0,rfl,rfl⟩))
  norm_num [Function.comp_apply,h,m,o,winding] at y

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [T2Space W]

omit [T2Space Y] in
theorem flank_detects {b : Bool} (d : Joint i (inlet b) f v)
    (a : IsEmbedding g) (h : ∀ x y, f x ≠ g y)
    (s : ∀ w, (∃ x, f x = w) ∨ (∃ y, g y = w) ∨ ∃ u, v u = w)
    (e : ∀ t, v (outlet t) = k t) (u : Detects k) : Detects i := by
  let R := Set.range g ∪ Set.range v
  have : CompactSpace R := isCompact_iff_compactSpace.mp
    ((isCompact_range a.continuous).union (isCompact_range d.right.continuous))
  let p (x : Product) : R := ⟨v x,.inr ⟨x,rfl⟩⟩
  have l : IsEmbedding p := IsEmbedding.of_comp (d.right.continuous.subtype_mk _)
    continuous_subtype_val d.right
  have t : Joint i (p ∘ inlet b) f (Subtype.val : R → W) := by
    refine ⟨d.left,IsEmbedding.subtypeVal,fun x y => ?_⟩
    constructor
    · intro z
      rcases y.prop with ⟨w,j⟩|⟨w,j⟩
      · exact (h x w (z.trans j.symm)).elim
      obtain ⟨r,rfl,rfl⟩ := (d.meet _ _).mp (z.trans j.symm)
      exact ⟨r,rfl,Subtype.ext j.symm⟩
    rintro ⟨t,rfl,rfl⟩
    exact d.touch t
  have o : Spans f (Subtype.val : R → W) := by
    intro w
    rcases s w with t|t
    · exact .inl t
    exact .inr ⟨⟨w,t⟩,rfl⟩
  apply t.inherit o (d.embedding (inlet_embedding b)) (l.comp (inlet_embedding b)) u
    (r := p ∘ outlet) (l.continuous.comp outlet_embedding.continuous)
  exact e

theorem Junction.detects (a : Junction i j k f g v) (u : Detects k) : Detects i ∧ Detects j :=
  ⟨flank_detects a.left a.right.left a.apart a.cover a.result u,
    flank_detects a.right a.left.left (fun y x => (a.apart x y).symm)
      (fun z => by rcases a.cover z with b|b|b
                   · exact .inr (.inl b)
                   · exact .inl b
                   exact .inr (.inr b)) a.result u⟩

end Jones.Arborescent.Pillow.Geometry.Graph
