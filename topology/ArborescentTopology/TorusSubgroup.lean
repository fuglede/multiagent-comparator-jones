import ArborescentTopology.SphereGroup

/-!
# An embedded rank-two free abelian subgroup of the fundamental group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods (First classOf torus_basis)

theorem lattice (z : Plane) :
    Nonempty (FundamentalGroup Torus (wrap z) ≃* Multiplicative (ℤ × ℤ)) := by
  let f : FundamentalGroup Torus (wrap z) →* Multiplicative (First Torus (wrap z)) :=
    ⟨⟨Multiplicative.ofAdd ∘ classOf,congrArg Multiplicative.ofAdd class_one⟩,
      fun p q => congrArg Multiplicative.ofAdd (class_mul p q)⟩
  have t : Function.Bijective f :=
    ⟨fun _ _ h => torus_injective _ (congrArg Multiplicative.toAdd h),
      fun a => by
        obtain ⟨p,h⟩ := Periods.class_onto _ a.toAdd
        exact ⟨p,congrArg Multiplicative.ofAdd h⟩⟩
  obtain ⟨e,_⟩ := torus_basis z
  exact ⟨(MulEquiv.ofBijective f t).trans e.toMultiplicative⟩

variable {W : Type} [TopologicalSpace W] [PathConnectedSpace W]

theorem IncompressibleTorus.subgroup (t : IncompressibleTorus W) (x : W) :
    ∃ r : Multiplicative (ℤ × ℤ) →* FundamentalGroup W x, Function.Injective r := by
  obtain ⟨i,e,h⟩ := t
  obtain ⟨m⟩ := lattice 0
  let f := FundamentalGroup.map (⟨i,e.continuous⟩ : C(Torus,W)) (wrap 0)
  let g := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (i (wrap 0)) x
  exact ⟨g.toMonoidHom.comp (f.comp m.symm.toMonoidHom),
    g.injective.comp ((h (wrap 0)).comp m.symm.injective)⟩

theorem IncompressibleTorus.infinite (t : IncompressibleTorus W) (x : W) :
    Infinite (FundamentalGroup W x) := by
  obtain ⟨r,h⟩ := t.subgroup x
  exact Infinite.of_injective r h

end Jones.Arborescent.Pillow.Geometry.Holonomy
