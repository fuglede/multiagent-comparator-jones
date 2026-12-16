import ArborescentTopology.DrawBracket
import Proofs.ConwaySpan
import Proofs.ConwayFamilyJets

/-!
# Writhe of the actual crossing diagrams in Section 8
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open Raw.Examples

namespace Series

def arrows : Flow := ((true,false),(false,true))

theorem hand_shape (b : Bool) : (draw (hand b)).wires = .h ∧
    signedCount (draw (hand b)) arrows = FamilyPoly.frame b := by
  cases b <;> decide +kernel

theorem partner_shape : (draw partner).wires = .v ∧
    signedCount (draw partner) arrows = FamilyPoly.frame false := by
  decide +kernel

theorem series_shape (b : Bool) (cs : List Bool) :
    (draw (series b cs)).wires = .h ∧
    signedCount (draw (series b cs)) arrows = FamilyPoly.twistSum b cs := by
  induction cs with
  | nil => exact hand_shape b
  | cons c cs i =>
    have t := hand_shape c
    rw [series, draw, wires, signedCount, t.1, i.1, FamilyPoly.twistSum]
    exact ⟨rfl, congrArg₂ Int.add t.2 i.2⟩

theorem cycle (b : Bool) (cs : List Bool) : SingleCycle (draw (series b cs)) (draw partner) := by
  rw [SingleCycle, (series_shape b cs).1, partner_shape.1]
  unfold Wiring.single
  decide

theorem computed (b : Bool) (cs : List Bool) :
    writhe (draw (series b cs)) (draw partner) = FamilyPoly.writhe b cs := by
  dsimp only [writhe]
  rw [(series_shape b cs).1, partner_shape.1]
  exact congrArg₂ Int.add (series_shape b cs).2 partner_shape.2

theorem oriented (b : Bool) (cs : List Bool) :
    Writhe (draw (series b cs)) (draw partner) (FamilyPoly.writhe b cs) :=
  (writhe_iff _ _ (cycle b cs) _).mpr (computed b cs).symm

theorem coefficients (b : Bool) (cs : List Bool) (k : ℤ) :
    coeff (polynomial (draw (series b cs)) (draw partner)) k =
    coeff (readT (FamilyPoly.polynomialA b cs)) k := by
  have a := draw_represents _ _ (cycle b cs)
  rw [computed] at a
  rw [← FamilyPoly.sub_coeff, ← FamilyPoly.sub_coeff (readT _), ← a, FamilyPoly.represent b cs]

theorem low_example :
    IsCircle ((draw lower).close (draw fifth)) ∧ writhe (draw lower) (draw fifth) = 10 ∧
    V.UnitVal (value (polynomial (draw lower) (draw fifth))) ∧
    curvature (polynomial (draw lower) (draw fifth)) = 48 ∧
    (draw lower).count + (draw fifth).count = 10 := by
  have s : SingleCycle (draw lower) (draw fifth) := by
    unfold SingleCycle Wiring.single
    decide +kernel
  have t := draw_represents _ _ s
  refine ⟨single_circle _ _ s, by decide +kernel, t.unit low.1, ?_, ?_⟩
  · exact Rat.intCast_inj.mp ((t.invariants.2.symm.trans low.2.1).trans
      (show (48:Rat) = ((48:ℤ):Rat) by decide +kernel))
  · rw [draw_count, draw_count, low.2.2]

end Series

end Jones.Arborescent.Pillow.Geometry.Diagram
