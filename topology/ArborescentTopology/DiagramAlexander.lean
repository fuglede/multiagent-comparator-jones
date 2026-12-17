import ArborescentTopology.MeridianAction

/-!
# The dual Alexander action of a primitive diagram exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Jones.Arborescent.Boundary (det)

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {v : V}

/-- The image of the peripheral curve in the exterior fundamental group. -/
def peripheral (k : Continuous i) (z : Plane) (m : V) : FundamentalGroup X (i (wrap z)) :=
  FundamentalGroup.map ⟨i,k⟩ _ (.of (.mk (curve z m)))

theorem peripheral_period (k : Continuous i) (z : Plane) (m : V)
    {c : Cochain X ℤ} (h : Closed c) (u : Traces i v c (-1)) :
    evaluate h (i (wrap z)) (classOf (peripheral k z m)) = det m v := by
  rw [peripheral,← induced_class]
  exact (cycle_inclusion k h u z m).trans (by simp [det];ring)

def operator (G : Type) [AddCommGroup G] (g : G ≃+ G) : Module.End ℚ (G →+ ℚ) where
  toFun f := f.comp g.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagram (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) :
    let U := Piece.diagram d
    let x := U.cover.port (wrap z)
    ∃ c : Cochain U.X ℤ, ∃ h : Closed c,
      Generator h ∧ Traces U.cover.port d.raw.vec c (-1) ∧
      IsCoveringMap (projection c) ∧ PathConnectedSpace (Sheet c) ∧
      ∃ F : H1 (Sheet c) ≃ₗ[ℚ] (IntegralModule U.X x →+ ℚ),
        ∀ m : V, ∀ b : H1 (Sheet c),
          F (actionOne h (det m d.raw.vec) b) =
            operator _ (conjugation (peripheral U.cover.embedding.continuous z m)) (F b) := by
  have P := diagram_profile d a
  let k := (Piece.diagram d).cover.embedding.continuous
  have := (Piece.diagram d).cover.connected
  have := (diagram_extension d).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (Piece.diagram d).X)
  obtain ⟨c,h,u⟩ := P.extend (-1 : ℤ)
  have g := generator P k (diagram_extension d) h u
  let s : Sheet c := ⟨(Piece.diagram d).cover.port (wrap z),0⟩
  refine ⟨c,h,g,u,Sheet.cover h,Generator.connected h g,
    dualAlexander (diagram_extension d) h g s,fun m b => AddMonoidHom.ext ?_⟩
  exact dual_conjugation (diagram_extension d) h g s _ (peripheral k z m)
    (peripheral_period k z m h u) b

end Jones.Arborescent.Pillow.Geometry.Alexander
