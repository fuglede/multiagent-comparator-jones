import ArborescentTopology.PortTransfer

/-!
# Constructing marked double covers of product gluings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {i : Torus → X} {j : Torus → Y} {k : Torus → W}

def Covered (i : Torus → X) :=
  ∃ (x : Raw.Expr) (A : Set Ball) (C : TangleCover X A),
    Placed SumBall.join x A ∧ Axial C ∧ C.port = i

theorem solid : Covered wall :=
  ⟨.flat,Ball.flat,standard,rfl,standard_axial,rfl⟩

theorem Covered.embedding (p : Covered i) : IsEmbedding i := by
  obtain ⟨_,_,C,_,_,rfl⟩ := p
  exact C.embedding

theorem Covered.collar (p : Covered i) : Nonempty (Charts.Collar i) := by
  obtain ⟨_,_,_,_,a,rfl⟩ := p
  obtain ⟨F,_⟩ := a.collar
  exact ⟨F⟩

theorem Covered.transport (p : Covered i) (e : X ≃ₜ Y) (h : ∀ t, e (i t) = j t) :
    Covered j := by
  obtain ⟨x,A,C,b,a,rfl⟩ := p
  exact ⟨x,A,move e C,b,axial e C a,funext h⟩

theorem matrix_word (g : M) (h : g.det = 1) : ∃ w : M.Word, w.val = g := by
  let n := g.a.natAbs+g.b.natAbs+g.c.natAbs+g.d.natAbs
  have t : g.Small n := by unfold M.Small n;omega
  obtain ⟨w,e,_⟩ := M.short n g h t
  exact ⟨w,e⟩

theorem Covered.mark (p : Covered i) (g : M.Marking) (h : g.linearPart.det = 1) :
    Covered (i ∘ lift g) := by
  obtain ⟨x,A,C,b,a,rfl⟩ := p
  obtain ⟨w,t⟩ := matrix_word _ (undo_det h)
  refine ⟨Raw.applyWord w false x,_,C.marked (undoMark g) (undo_det h),?_,
    a.mark _ _,?_⟩
  · rw [← t]
    exact Redraw.word_placed _ _ b
  funext z
  apply congrArg C.port
  apply (rechart (undoMark g) (undo_det h)).symm_apply_eq.mpr
  change z = lift (undoMark g) (lift g z)
  rw [lift_comp,undo_compose h,lift_id]

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [T2Space W]

theorem annular_cover (a : Covered i) (b : Covered j)
    {p : X → W} {q : Y → W} (s : Joint (i ∘ belt true) (j ∘ belt false) p q)
    (t : Spans p q) (l : ∀ z, p (i (belt false z)) = k (belt false z))
    (r : ∀ z, q (j (belt true z)) = k (belt true z)) : Covered k := by
  obtain ⟨x,A,C,d,u,rfl⟩ := a
  obtain ⟨y,B,D,e,v,rfl⟩ := b
  obtain ⟨F,h,m⟩ := (ports (attachments C D)).equivalence s (attachments C D).sides t
  have w : Covered (outer C D) :=
    ⟨.sum x y,_,horizontal_sum C D,⟨⟨0,0⟩,A,B,d,e,(action_id _).symm⟩,u.sum v,rfl⟩
  apply w.transport F
  intro z
  obtain ⟨i,z,rfl⟩ := belt_onto z
  cases i
  · rw [outer_left,h,l]
  rw [outer_right,m,r]

theorem junction {f : X → W} {g : Y → W} {v : Product → W}
    (a : Covered i) (b : Covered j) (c : Junction i j k f g v) : Covered k := by
  obtain ⟨F⟩ := a.collar
  obtain ⟨G⟩ := b.collar
  obtain ⟨_,_,s,t,l,r⟩ := c.reduce F G
  exact annular_cover a b s t l r

end Jones.Arborescent.Pillow.Geometry.Graph
