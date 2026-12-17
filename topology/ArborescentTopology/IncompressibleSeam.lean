import ArborescentTopology.Amalgamation
import ArborescentTopology.TrefoilSplice

/-!
# Fundamental groups of the two kinds of seams in branched covers
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A B : Set Ball}
    {C : TangleCover X A} {D : TangleCover Y B}

theorem sewn_torus (s : Periods.LocalExtension X) (t : Periods.LocalExtension Y)
    (a : Injects C.embedding.continuous) (b : Injects D.embedding.continuous) :
    let P := filling C D
    Injects P.left_continuous ∧ Injects P.right_continuous ∧
    Injects (P.left_continuous.comp C.embedding.continuous) := by
  have := C.connected
  have := D.connected
  have := Periods.torus_extension.local_paths
  obtain ⟨l,r⟩ := amalgamated (filling C D) s t a (b.comp (homeo seam))
  exact ⟨l,r,l.comp a⟩

theorem sewn_annulus (s : Periods.LocalExtension X) (t : Periods.LocalExtension Y)
    (a : Injects (C.embedding.continuous.comp (belt_embedding true).continuous))
    (b : Injects (D.embedding.continuous.comp (belt_embedding false).continuous)) :
    let P := attachments C D
    Injects P.left_continuous ∧ Injects P.right_continuous ∧
    Injects (P.left_continuous.comp P.a.continuous) := by
  have := C.connected
  have := D.connected
  have := Periods.tube_extension.local_paths
  obtain ⟨l,r⟩ := amalgamated (attachments C D) s t a b
  exact ⟨l,r,l.comp a⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
