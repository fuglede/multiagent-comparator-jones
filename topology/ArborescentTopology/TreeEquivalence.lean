import ArborescentTopology.InsertPants

/-!
# Closed trees of products are exactly standard covers of the presented links
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A B : Set Ball}

theorem Tree.marked {C : TangleCover X A} (p : Tree C.port)
    (g : M.Marking) (t : g.linearPart.det = 1) : Tree (C.marked g t).port :=
  .mark (undoMark g) (undo_det t) p

theorem Tree.moved {U : Piece A} (p : Tree U.cover.port) (h : Ball.Relative A B) :
    Tree (U.move h).cover.port := p

theorem diagram (d : Diagram) : Tree (Piece.diagram d).cover.port := by
  induction d with
  | horizontal => exact .disk
  | vertical =>
    apply Tree.moved (U := Piece.horizontal.mark M.turn ⟨0,0⟩ (by decide)) _ Piece.vertical_step
    exact Tree.marked (C := standard) .disk _ _
  | tile b =>
    apply Tree.moved (U := Piece.horizontal.mark _ ⟨0,0⟩ (Redraw.twist_det (exponent b)))
      _ (single_crossing b)
    exact Tree.marked (C := standard) .disk _ _
  | turn d ih => exact ih.marked ⟨M.turn,⟨0,1⟩⟩ (by decide)
  | translate k d ih => exact ih.marked ⟨M.one,k⟩ (show M.one.det = 1 by decide)
  | sum d e ih jh => exact ih.sum jh

theorem diagram_tree {K : Set Three.RoundThree} (P : Diagram.Presentation K) :
    ClosedTree (Branched.closure P).Space :=
  .glue (diagram P.left) (diagram P.right) Geometry.reflection (by decide)
    (ports (Branched.closure P)) (Branched.closure P).sides

theorem ClosedTree.transport (d : ClosedTree X) (e : X ≃ₜ W) : ClosedTree W := by
  cases d with
  | glue a b g h s t =>
    refine .glue a b g h ⟨e.isEmbedding.comp s.left,e.isEmbedding.comp s.right,?_⟩ ?_
    · intro x y
      rw [Function.comp_apply,Function.comp_apply,e.injective.eq_iff]
      exact s.meet _ _
    intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rcases t v with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨x,rfl⟩
    exact .inr ⟨y,rfl⟩

theorem of_presentation {K : Set Three.RoundThree} (P : Diagram.Presentation K)
    (e : W ≃ₜ (Branched.closure P).Space) : ClosedTree W :=
  (diagram_tree P).transport e.symm

theorem tree_iff [CompactSpace W] [T2Space W] : ClosedTree W ↔ Realized W := by
  refine ⟨realize,?_⟩
  rintro ⟨K,P,_,_,h,a⟩
  obtain ⟨e⟩ := Comparison.presented P h a (Screen.ambient_refl _)
  exact of_presentation P e

theorem presentation_iff [T2Space W] :
    ClosedTree W ↔ ∃ (K : Set Three.RoundThree) (P : Diagram.Presentation K),
      Nonempty (W ≃ₜ (Branched.closure P).Space) :=
  ⟨ClosedTree.presentation,fun ⟨_,P,⟨e⟩⟩ => of_presentation P e⟩

end Jones.Arborescent.Pillow.Geometry.Graph
