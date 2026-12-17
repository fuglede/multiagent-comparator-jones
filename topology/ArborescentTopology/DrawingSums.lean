import ArborescentTopology.DrawingLabels

/-!
# Carrying state labels through turns, translations and sums
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

omit [TopologicalSpace Y] in
theorem Strands.project {D : Strands α V} {P : X → Y} {a : Ball → X}
    (j : IsEmbedding a) (u : D.crosses xy)
    (l : ∀ x ∈ V, ∀ y ∈ V, xy x = xy y → P (a x) = P (a y)) :
    (D.push j).crosses P :=
  fun i => l _ (D.lands i false half) _ (D.lands i true half) (u i)

omit [TopologicalSpace Y] in
theorem Strands.together {D : Strands α A} {E : Strands β B} {P : X → Y}
    (m : A ∩ B ⊆ D.cut ∩ E.cut) (u : D.crosses P) (v : E.crosses P) :
    (D.join E m).crosses P := by
  rintro (i|i)
  · exact u i
  exact v i

theorem lift_embedding {g : M} (h : g.det = 1) (k) : IsEmbedding (Screen.lift g k) := by
  obtain ⟨f,e⟩ := lift_homeo h k
  exact e ▸ f.isEmbedding

namespace Drawing

variable [Fintype α] [Fintype β]

variable (B : Drawing d α) (C : Drawing e β)

def rotate : Drawing d.turn α where
  shape := action M.turn ⟨0,1⟩ B.shape
  relative := action_relative B.relative _ _ (by decide)
  regular := B.regular.rotate
  paths := B.paths.push (lift_embedding (g := M.turn) (by decide) ⟨0,1⟩)
  crosses := Strands.project _ B.crosses (fun x _ y _ h =>
    (turn_view x).1.trans ((congrArg Screen.turn h).trans (turn_view y).1.symm))
  edges := by
    exact (B.paths.cut_push (lift_embedding (g := M.turn) (by decide) ⟨0,1⟩)).symm ▸
      B.edges.image (Outside.lifted M.turn ⟨0,1⟩)
  size := B.size
  shade := B.shade
  assignment := B.assignment
  power := B.power
  resolves s := by
    obtain ⟨R,P,r,a⟩ := B.resolves s
    exact ⟨_,_,action_relative r M.turn ⟨0,1⟩ (by decide),
      a.push (lift_embedding (by decide) _) (Outside.lifted _ _)⟩

def shift (k : Jones.Arborescent.V) : Drawing (.translate k d) α where
  shape := action M.one k B.shape
  relative := action_relative B.relative _ _ (by decide)
  regular := B.regular.translate k
  paths := B.paths.push (lift_embedding (g := M.one) (by decide) k)
  crosses := by
    apply Strands.project _ B.crosses
    intro x _ y _ h
    obtain ⟨u,v,z⟩ := reduce_offset k
    change xy (Screen.lift M.one k x) = xy (Screen.lift M.one k y)
    rw [z,(flip_view ..).1,(flip_view ..).1,h]
  edges := by
    exact (B.paths.cut_push (lift_embedding (g := M.one) (by decide) k)).symm ▸
      B.edges.image (Outside.lifted M.one k)
  size := B.size
  shade := B.shade
  assignment := B.assignment
  power := B.power
  resolves s := by
    obtain ⟨R,P,r,a⟩ := B.resolves s
    exact ⟨_,_,action_relative r M.one k (by decide),
      a.push (lift_embedding (by decide) _) (Outside.lifted _ _)⟩

def combine : d.State × e.State ≃ (α ⊕ β → Bool) :=
  (B.assignment.prodCongr C.assignment).trans (Equiv.sumArrowEquivProdArrow α β Bool).symm

theorem combined_power (s : d.State) (t : e.State) :
    d.power s + e.power t = ∑ i, weight (Sum.elim B.shade C.shade i) (B.combine C (s,t) i) := by
  rw [Fintype.sum_sum_type,B.power,C.power]
  rfl

theorem sum_cross (i) : (B.paths.push (put_embedding i)).crosses xy :=
  Strands.project _ B.crosses (fun _ x _ y h =>
    (put_view i (B.regular.thin _ x)).1.trans
      ((congrArg (halfMap i) h).trans (put_view i (B.regular.thin _ y)).1.symm))

def add : Drawing (d.sum e) (α ⊕ β) where
  shape := Screen.put false '' B.shape ∪ Screen.put true '' C.shape
  relative := (join_relative B.relative C.relative).trans (put_relative ..)
  regular := B.regular.sum C.regular
  paths := (B.paths.push (put_embedding false)).join (C.paths.push (put_embedding true))
    (put_faces.compatible _ _ B.edges C.edges)
  crosses := Strands.together _ (B.sum_cross false) (C.sum_cross true)
  edges := by
    rw [Strands.cut_join,Strands.cut_push,Strands.cut_push]
    exact (B.edges.image (Outside.put false)).union (C.edges.image (Outside.put true))
  size := by rw [Nat.card_sum,B.size,C.size];rfl
  shade := Sum.elim B.shade C.shade
  assignment := B.combine C
  power s := B.combined_power C s.1 s.2
  resolves s := by
    obtain ⟨R,P,r,a⟩ := B.resolves s.1
    obtain ⟨L,Q,l,b⟩ := C.resolves s.2
    exact ⟨_,_,(join_relative r l).trans (put_relative ..),
      a.join b (put_embedding false) (put_embedding true) put_faces
        B.compact C.compact (compact_image r) (compact_image l),
      (a.base.image (Outside.put false)).union (b.base.image (Outside.put true)),
      (a.resolved.image (Outside.put false)).union (b.resolved.image (Outside.put true))⟩

end Drawing

theorem drawing (d : Diagram) : ∃ (α : Type) (_ : Fintype α), Nonempty (Drawing d α) := by
  induction d with
  | horizontal => exact ⟨Empty,inferInstance,no_tiles (.inl rfl)⟩
  | vertical => exact ⟨Empty,inferInstance,no_tiles (.inr rfl)⟩
  | tile i => exact ⟨Unit,inferInstance,⟨tile i⟩⟩
  | turn d ih =>
    obtain ⟨A,u,⟨B⟩⟩ := ih
    exact ⟨A,u,⟨B.rotate⟩⟩
  | translate k d ih =>
    obtain ⟨A,u,⟨B⟩⟩ := ih
    exact ⟨A,u,⟨B.shift k⟩⟩
  | sum d e ih jh =>
    obtain ⟨A,u,⟨B⟩⟩ := ih
    obtain ⟨L,v,⟨C⟩⟩ := jh
    exact ⟨A ⊕ L,inferInstance,⟨B.add C⟩⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
