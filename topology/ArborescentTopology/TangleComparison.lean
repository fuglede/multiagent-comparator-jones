import ArborescentTopology.PortSign

/-!
# Uniqueness of the standard tangle cover with its full torus marking
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y A}

def deckMap (C : TangleCover X A) : X ≃ₜ X where
  toFun := C.deck
  invFun := C.deck
  left_inv := C.branch.invol
  right_inv := C.branch.invol
  continuous_toFun := C.branch.continuous
  continuous_invFun := C.branch.continuous

theorem on_port (e : X ≃ₜ Y) (a : ∀ x, D.map (e x) = C.map x) (t : Torus) :
    e (C.port t) = D.port t ∨ e (C.port t) = D.port (-t) := by
  rw [← D.equivariant,← D.branch.orbit,a,C.over,D.over]

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

theorem marked (c : Axial C) (d : Axial D) :
    ∃ e : X ≃ₜ Y, (∀ x, D.map (e x) = C.map x) ∧ (∀ x, e (C.deck x) = D.deck (e x)) ∧
      ∀ t, e (C.port t) = D.port t := by
  obtain ⟨f,p,a⟩ := over_ball c d
  suffices ∃ e : X ≃ₜ Y, (∀ x, D.map (e x) = C.map x) ∧
      (∀ x, e (C.deck x) = D.deck (e x)) ∧ e (C.port (mid,mid)) = D.port (mid,mid) by
    obtain ⟨e,b,j,u⟩ := this
    exact ⟨e,b,j,port_agreement (e.continuous.comp C.embedding.continuous)
      D.embedding (on_port e b) u⟩
  rcases on_port f p (mid,mid) with h|h
  · exact ⟨f,p,a,h⟩
  refine ⟨f.trans (deckMap D),fun x => (D.branch.over _).trans (p x),
    fun x => congrArg D.deck (a x),?_⟩
  change D.deck (f _) = _
  rw [h,← D.equivariant,D.branch.invol _]

theorem relative {C : TangleCover X A} {E : TangleCover Y B} (c : Axial C) (d : Axial E)
    (u : Ball.Relative A B) :
    ∃ e : X ≃ₜ Y, (∀ x, e (C.deck x) = E.deck (e x)) ∧ ∀ t, e (C.port t) = E.port t := by
  let U : Piece A := ⟨X,C⟩
  obtain ⟨e,_,a,b⟩ := marked (Axial.move (U := U) c u) d
  exact ⟨e,a,b⟩

theorem diagram_port (d : Diagram) {C : TangleCover X d.realize} (c : Axial C) :
    ∃ e : X ≃ₜ (Piece.diagram d).X, (∀ x, e (C.deck x) = (Piece.diagram d).cover.deck (e x)) ∧
      ∀ t, e (C.port t) = (Piece.diagram d).cover.port t := by
  obtain ⟨e,_,a,b⟩ := marked c (diagram_axial d)
  exact ⟨e,a,b⟩

end Jones.Arborescent.Pillow.Geometry.Comparison
