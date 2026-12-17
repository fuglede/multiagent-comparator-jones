import ArborescentTopology.SeriesGroups

/-!
# Transporting a free product decomposition through three group isomorphisms
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {A B G X Y W : Type} [Group A] [Group B] [Group G] [Group X] [Group Y] [Group W]

def FreeJoin.transport (J : FreeJoin A B G) (l : X ≃* A) (r : Y ≃* B) (e : G ≃* W) :
    FreeJoin X Y W where
  left := e.toMonoidHom.comp (J.left.comp l.toMonoidHom)
  right := e.toMonoidHom.comp (J.right.comp r.toMonoidHom)
  generate := by
    intro S a b w
    obtain ⟨g,rfl⟩ := e.surjective w
    apply J.generate (S.comap e.toMonoidHom) _ _ g
    · rintro _ ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := l.surjective u
      exact a ⟨x,rfl⟩
    rintro _ ⟨v,rfl⟩
    obtain ⟨y,rfl⟩ := r.surjective v
    exact b ⟨y,rfl⟩
  extend := by
    intro H _ p q
    obtain ⟨f,s,t⟩ := J.extend (p.comp l.symm.toMonoidHom) (q.comp r.symm.toMonoidHom)
    refine ⟨f.comp e.symm.toMonoidHom,fun x => ?_,fun y => ?_⟩
    · simp [s]
    simp [t]

theorem FreeJoin.unit_left (J : FreeJoin A B G) (h : Subsingleton A) :
    Nonempty (B ≃* G) := by
  refine ⟨MulEquiv.ofBijective J.right ⟨J.injective.2,?_⟩⟩
  intro g
  apply J.generate J.right.range _ le_rfl g
  rintro _ ⟨a,rfl⟩
  rw [h.elim a 1,map_one]
  exact J.right.range.one_mem

theorem FreeJoin.unit_right (J : FreeJoin A B G) (h : Subsingleton B) :
    Nonempty (A ≃* G) := by
  refine ⟨MulEquiv.ofBijective J.left ⟨J.injective.1,?_⟩⟩
  intro g
  apply J.generate J.left.range le_rfl _ g
  rintro _ ⟨b,rfl⟩
  rw [h.elim b 1,map_one]
  exact J.left.range.one_mem

end Jones.Arborescent.Pillow.Geometry.Holonomy
