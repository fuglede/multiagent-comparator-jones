import ArborescentTopology.FoldedFactors

/-!
# Additivity of the minimum number of generators of a free product
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid Reduced

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]

theorem rank_list [Group.FG G] (L : List G) (h : Subgroup.closure {x | x ∈ L} = ⊤) :
    Group.rank G ≤ L.length := by
  classical
  exact (Group.rank_le (S := L.toFinset) (by rwa [List.coe_toFinset])).trans L.toFinset_card_le

open Reduced.Folding in
theorem coprod_lower (F : Bool → Type) [∀ i, Group (F i)]
    [Group.FG (F false)] [Group.FG (F true)] [Group.FG (CoprodI F)] :
    Group.rank (F false) + Group.rank (F true) ≤ Group.rank (CoprodI F) := by
  obtain ⟨S,t,h⟩ := Group.rank_spec (CoprodI F)
  obtain ⟨_,b⟩ := start_budget S.toList (by simpa only [Finset.mem_toList,Finset.setOfPred_mem] using h)
  obtain ⟨D,r,s⟩ := stabilize b
  have u := s.size r
  obtain ⟨o,_,j,_⟩ := r
  have v := Nat.add_le_add (rank_list _ (s.generate j false)) (rank_list _ (s.generate j true))
  rw [Folding.size] at v
  rw [Finset.length_toList,t] at u
  exact v.trans u

theorem range_closure {S : Set A} (h : Subgroup.closure S = ⊤) (f : A →* G)
    {T : Set G} (d : f '' S ⊆ T) : f.range ≤ Subgroup.closure T := by
  have v := Subgroup.closure_mono d
  rwa [← MonoidHom.map_closure,h,Subgroup.map_top] at v

namespace FreeJoin

variable (J : FreeJoin A B G) [Group.FG A] [Group.FG B]

include J in
theorem generators : ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
    S.card ≤ Group.rank A + Group.rank B := by
  classical
  obtain ⟨s,a,b⟩ := Group.rank_spec A
  obtain ⟨t,c,d⟩ := Group.rank_spec B
  refine ⟨s.image J.left ∪ t.image J.right,?_,?_⟩
  · rw [Finset.coe_union,Finset.coe_image,Finset.coe_image]
    exact (Subgroup.eq_top_iff' _).mpr (J.generate _
      (range_closure b _ Set.subset_union_left) (range_closure d _ Set.subset_union_right))
  rw [← a,← c]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

include J in
theorem fg : Group.FG G := by
  obtain ⟨S,h,_⟩ := J.generators
  exact Group.fg_iff.mpr ⟨_,h,S.finite_toSet⟩

include J in
theorem rank [Group.FG G] : Group.rank G = Group.rank A + Group.rank B := by
  obtain ⟨_,t,h⟩ := J.generators
  refine le_antisymm ((Group.rank_le t).trans h) ?_
  obtain ⟨e⟩ := J.equivalence
  have := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  rw [Group.rank_congr e]
  have : Group.FG (pairGroup A B false) := ‹Group.FG A›
  have : Group.FG (pairGroup A B true) := ‹Group.FG B›
  exact coprod_lower (pairGroup A B)

end FreeJoin

end Jones.Arborescent.Pillow.Geometry.Holonomy
