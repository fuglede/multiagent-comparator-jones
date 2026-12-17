import ArborescentTopology.SeamGroups

/-!
# Transporting the free factor constraint on fundamental groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Periods Patch Reduced
attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

def FixedLoops (X : Type) [TopologicalSpace X] :=
  ∀ x : X, FixesFactor (FundamentalGroup X x)

theorem fixed_at [PathConnectedSpace X] {x : X} (h : FixesFactor (FundamentalGroup X x)) :
    FixedLoops X := by
  intro y F inst f u
  exact h.equiv (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y) f u

theorem FixedLoops.move [CompactSpace X] [T2Space X] [T2Space Y]
    (h : FixedLoops Y) (e : X ≃ₜ Y) : FixedLoops X := by
  intro x F inst f u
  obtain ⟨i⟩ := Alexander.loop_equivalence e x
  exact FixesFactor.equiv (h (e x)) i.symm f u

variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]

theorem fixed_sum (s : LocalExtension X) (t : LocalExtension Y)
    (p : Independent (across C true) (around C true))
    (q : Independent (across D false) (around D false))
    (l : FixesFactor (AtPort C true) ∨ IsMulCommutative (AtPort C true))
    (r : FixesFactor (AtPort D false) ∨ IsMulCommutative (AtPort D false)) :
    FixedLoops (attachments C D).Space := by
  have := (horizontal_sum C D).connected
  have := (cover_extension (attach_match C D) s t tube_extension).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (attachments C D).Space)
  exact fixed_at (fixed_annulus s t p q l r)

theorem fixed_close (s : LocalExtension X) (t : LocalExtension Y)
    (p : Injects C.embedding.continuous) (q : Injects D.embedding.continuous)
    (l : FixedLoops X) (r : FixedLoops Y) : FixedLoops (filling C D).Space := by
  have := filling_connected C D
  have := (cover_extension (filling_match C D) s t torus_extension).local_paths
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := (filling C D).Space)
  exact fixed_at (fixed_filling (C := C) (D := D) s t p q (l _) (r _))

end Jones.Arborescent.Pillow.Geometry.Holonomy
