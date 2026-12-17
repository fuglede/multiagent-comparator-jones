import ArborescentTopology.FreeRank

/-!
# Ranks of perfect groups and products of binary icosahedral groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid Reduced

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

theorem FreeJoin.fg_parts (J : FreeJoin A B G) [Group.FG G] : Group.FG A ∧ Group.FG B := by
  obtain ⟨p,l,_⟩ := J.extend (MonoidHom.id _) 1
  obtain ⟨q,_,r⟩ := J.extend 1 (MonoidHom.id _)
  exact ⟨Group.fg_of_surjective (f := p) (fun x => ⟨_,l x⟩),
    Group.fg_of_surjective (f := q) (fun x => ⟨_,r x⟩)⟩

theorem rank_cyclic [Group.FG G] (k : Group.rank G ≤ 1) : IsCyclic G := by
  obtain ⟨S,h,a⟩ := Group.rank_spec G
  obtain ⟨g,b⟩ := Finset.card_le_one_iff_subset_singleton.mp (h.trans_le k)
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨g,?_⟩
  rw [Subgroup.zpowers_eq_closure,← Finset.coe_singleton]
  exact top_unique (a.symm.trans_le (Subgroup.closure_mono (Finset.coe_subset.mpr b)))

theorem perfect_rank [Group.FG G] [Nontrivial G] (h : Subsingleton (Group.Abelianization G)) :
    2 ≤ Group.rank G := by
  by_contra! a
  have := rank_cyclic (G := G) (by omega)
  have := IsCyclic.isMulCommutative (α := G)
  obtain ⟨g,k,d⟩ := exists_pair_ne G
  have e := congrArg (Group.Abelianization.lift (MonoidHom.id G))
    (h.elim (Group.Abelianization.of g) (Group.Abelianization.of k))
  rw [Group.Abelianization.lift_apply_of,Group.Abelianization.lift_apply_of] at e
  exact d e

theorem Five.rank : Group.rank Five.Group5 = 2 := by
  have : Nontrivial Five.Group5 := by
    refine not_subsingleton_iff_nontrivial.mp fun v => ?_
    have d : Nat.card Five.Group5 = 1 := Nat.card_unique
    rw [Five.order] at d
    contradiction
  refine le_antisymm ?_ (perfect_rank (five_perfect (.refl _)))
  apply rank_list [Five.a,Five.b]
  exact (Subgroup.eq_top_iff' _).mpr (Five.binary.2.2 _
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))

variable {n : ℤ}

theorem FiveProduct.fg (t : FiveProduct G n) : Group.FG G := by
  induction t with
  | empty => infer_instance
  | single e => exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  | join J _ _ _ _ => exact J.fg
  | iso e _ _ => exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

theorem FiveProduct.rank (t : FiveProduct G n) : (letI := t.fg; (Group.rank G : ℤ)) = 2*n := by
  induction t with
  | @empty G _ _ => rw [Group.rank_eq_zero];simp
  | single e =>
    have := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    rw [Group.rank_congr e,Five.rank];simp
  | join J l r a b =>
    have := l.fg
    have := r.fg
    have := J.fg
    rw [J.rank,Int.natCast_add,a,b,mul_add]
  | iso e z a =>
    have := z.fg
    have := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    rw [Group.rank_congr e,a]

end Jones.Arborescent.Pillow.Geometry.Holonomy
