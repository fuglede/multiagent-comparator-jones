import ArborescentTopology.LoopInjection
import ArborescentTopology.PushoutImports

/-!
# Both pieces inject on the full fundamental group across an incompressible seam
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid

def pairGroup (A B : Type) : Bool → Type
  | false => A
  | true => B

instance (A B : Type) [Group A] [Group B] : (i : Bool) → Group (pairGroup A B i)
  | false => ‹Group A›
  | true => ‹Group B›

theorem amalgam {H A B : Type} [Group H] [Group A] [Group B]
    (f : H →* A) (g : H →* B) (a : Function.Injective f) (b : Function.Injective g) :
    ∃ (L : Type) (_ : Group L) (u : A →* L) (v : B →* L),
      Function.Injective u ∧ Function.Injective v ∧ ∀ z, u (f z) = v (g z) := by
  let φ : ∀ i, H →* pairGroup A B i := by
    rintro (_|_)
    · exact f
    exact g
  have t : ∀ i : Bool, Function.Injective (φ i) := by
    rintro (_|_)
    · exact a
    exact b
  refine ⟨PushoutI φ,_,PushoutI.of (φ := φ) false,PushoutI.of (φ := φ) true,
    PushoutI.of_injective t _,PushoutI.of_injective t _,?_⟩
  intro z
  exact (PushoutI.of_apply_eq_base φ false z).trans (PushoutI.of_apply_eq_base φ true z).symm

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [CompactSpace Z]
    (P : Ports Z X Y)
    [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]

theorem amalgamated (s : Periods.LocalExtension X) (t : Periods.LocalExtension Y)
    (a : Injects P.a.continuous) (b : Injects P.b.continuous) :
    Injects P.left_continuous ∧ Injects P.right_continuous := by
  obtain ⟨o⟩ := (inferInstance : Nonempty Z)
  obtain ⟨L,_,f,g,u,v,m⟩ := amalgam (FundamentalGroup.map (inlet P) o)
    (FundamentalGroup.map (outlet P) o) (a o) (b o)
  obtain ⟨c,l,r⟩ := extend_loops P s t o f g m
  have := s.local_paths
  have := t.local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := Y)
  constructor
  · apply injects_at (P.l o)
    intro p q e
    have d : p.toPath.map (leftSide P) = q.toPath.map (leftSide P) :=
      congrArg FundamentalGroup.toPath e
    exact u ((l p.toPath).symm.trans ((congrArg c.val d).trans (l q.toPath)))
  apply injects_at (P.r o)
  intro p q e
  have d : p.toPath.map (rightSide P) = q.toPath.map (rightSide P) :=
    congrArg FundamentalGroup.toPath e
  exact v ((r p.toPath).symm.trans ((congrArg c.val d).trans (r q.toPath)))

end Jones.Arborescent.Pillow.Geometry.Holonomy
