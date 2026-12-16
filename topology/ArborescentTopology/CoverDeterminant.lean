import ArborescentTopology.FillingProfile

/-!
# The oriented state sum at −1 and periods on the branched double cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Raw.Laurent Three

theorem pairing_value {a b : Raw.Expr} {w : ℤ} {v : Poly} (h : Represents a b w v) :
    a.vec.pair b.vec = value v ∨ a.vec.pair b.vec = -value v := by
  have t := h.invariants.1
  have u := a.atVec
  have r := b.atVec
  open Jones.TL₂.SecondOrder in
    have e : (pair a.col b.col).c = (a.vec.pair b.vec : Rat) := by
      simp only [Raw.At,pair,TL₂.SecondOrder.join,mul,add,TL₂.SecondOrder.shift,TL₂.SecondOrder.neg,V.pair] at u r ⊢
      push_cast
      grind
    rw [e] at t
    exact t.imp Int.cast_inj.mp (fun j => Int.cast_inj.mp (by rw [j,Int.cast_neg]))

theorem Cyclic.neg {X : Type} [TopologicalSpace X] {i : Torus → X} {x : V} {n : ℤ}
    (h : Cyclic i x n) : Cyclic i x (-n) where
  primitive := h.primitive
  restrict t := by
    obtain ⟨a,p,q,r⟩ := h.restrict t
    exact ⟨a,p,by rw [neg_smul,q,neg_zero],r⟩
  extend a e := h.extend a (by simpa using e)

variable {K : Set RoundThree} (P : Diagram.Presentation K)

def splitting := (closure P).left ∘ (Piece.diagram P.left).cover.port

theorem splitting_continuous : Continuous (splitting P) :=
  (closure P).left_continuous.comp (Piece.diagram P.left).cover.embedding.continuous

theorem diagram_cyclic (h : IsConnected K)
    (l : Primitive P.left.raw.vec) (r : Primitive P.right.raw.vec) :
    Cyclic (splitting P) P.left.raw.vec (value P.coefficients) := by
  have t := filling_cyclic (diagram_profile P.left l) (diagram_profile P.right r)
  rcases pairing_value (Diagram.oriented_represents _ _ (P.single h)) with e|e
  · rw [e] at t
    exact t
  rw [e] at t
  have a := t.neg
  rw [neg_neg] at a
  exact a

theorem unit_columns (h : IsConnected K) (u : V.UnitVal (value P.coefficients)) :
    Primitive P.left.raw.vec ∧ Primitive P.right.raw.vec := by
  have r := Diagram.oriented_represents _ _ (P.single h)
  have e := (P.left.raw.atVec.unit P.right.raw.atVec).mp (r.det u)
  exact ⟨Primitive.of_pair e,Primitive.of_pair (y := P.left.raw.vec) (by
    rwa [show P.right.raw.vec.pair P.left.raw.vec = P.left.raw.vec.pair P.right.raw.vec by
      unfold V.pair;ring])⟩

theorem unit_exact (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    {G : Type} [AddCommGroup G] {c : Cochain (closure P).Space G} (t : Closed c) : Exact c := by
  obtain ⟨l,r⟩ := unit_columns P h u
  exact (diagram_cyclic P h l r).unit u t

end Jones.Arborescent.Pillow.Geometry.Periods
