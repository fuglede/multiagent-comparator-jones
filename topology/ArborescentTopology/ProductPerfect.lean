import ArborescentTopology.SignedOccurrence

/-!
# Triviality of abelianization is equivalent to triviality for each free factor
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {G A B : Type} [Group G] [Group A] [Group B]

theorem FreeJoin.perfect (J : FreeJoin A B G) :
    Subsingleton (Group.Abelianization G) ↔
      Subsingleton (Group.Abelianization A) ∧ Subsingleton (Group.Abelianization B) := by
  constructor
  · intro h
    constructor
    · apply perfect_of_maps
      intro T _ f x
      obtain ⟨p,l,_⟩ := J.extend f 1
      exact (l x).symm.trans (perfect_map h p _)
    apply perfect_of_maps
    intro T _ f y
    obtain ⟨p,_,r⟩ := J.extend 1 f
    exact (r y).symm.trans (perfect_map h p _)
  rintro ⟨l,r⟩
  apply perfect_of_maps
  intro T _ f a
  apply MonoidHom.mem_ker.mp (J.generate f.ker _ _ a)
  · rintro _ ⟨x,rfl⟩
    exact MonoidHom.mem_ker.mpr (perfect_map l (f.comp J.left) x)
  rintro _ ⟨y,rfl⟩
  exact MonoidHom.mem_ker.mpr (perfect_map r (f.comp J.right) y)

end Jones.Arborescent.Pillow.Geometry.Holonomy
