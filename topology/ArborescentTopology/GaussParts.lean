import ArborescentTopology.WindowRule

/-!
# Enumerating an arbitrary set of crossings and its complement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

def entries (α : Type) [Fintype α] := List.ofFn (Fintype.equivFin α).symm

theorem entries_mem [Fintype α] (a : α) : a ∈ entries α :=
  List.mem_ofFn.mpr ((Fintype.equivFin α).symm.surjective a)

theorem entries_unique (α : Type) [Fintype α] : (entries α).Nodup :=
  List.nodup_ofFn_ofInjective (Fintype.equivFin α).symm.injective

theorem entries_perm [Fintype α] (e : Equiv.Perm α) :
    ((entries α).map e).Perm (entries α) := by
  rw [entries,List.map_ofFn]
  exact enum_perm e

theorem entries_pair (α : Type) [Fintype α] :
    ((entries α).flatMap fun a => [(a,false),(a,true)]).Perm (entries (α × Bool)) := by
  have t : ((entries α).flatMap fun a => [(a,false),(a,true)]).Nodup := by
    refine List.nodup_flatMap.mpr ⟨by simp,?_⟩
    refine List.Pairwise.imp ?_ (entries_unique α)
    intro a b h
    simp [Function.onFun,List.disjoint_left,h]
  rw [List.perm_ext_iff_of_nodup t (entries_unique _)]
  rintro ⟨a,b⟩
  cases b <;> simp [List.mem_flatMap,entries_mem]

abbrev Away (f : α → β) := {y : β // y ∉ range f}

theorem entries_split [Fintype α] [Fintype β] {f : α → β} (h : Function.Injective f) :
    ((entries α).map f ++ (entries (Away f)).map Subtype.val).Perm (entries β) := by
  have t : ((entries α).map f ++ (entries (Away f)).map Subtype.val).Nodup := by
    refine List.nodup_append.mpr ⟨(entries_unique _).map h,
      (entries_unique _).map Subtype.val_injective,?_⟩
    intro x u y v e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
    exact j.prop ⟨i,e⟩
  rw [List.perm_ext_iff_of_nodup t (entries_unique _)]
  intro y
  refine iff_of_true ?_ (entries_mem _)
  rw [List.mem_append,List.mem_map,List.mem_map]
  by_cases a : y ∈ range f
  · obtain ⟨i,rfl⟩ := a
    exact .inl ⟨i,entries_mem _,rfl⟩
  exact .inr ⟨⟨y,a⟩,entries_mem _,rfl⟩

theorem entries_replace [Fintype α] (z : α) (a b : α → ι) (h : ∀ i, i ≠ z → a i = b i) :
    (b z :: (entries α).map a).Perm (a z :: (entries α).map b) := by
  have t := List.perm_cons_erase (entries_mem z)
  refine List.Perm.trans ((t.map a).cons _) (List.Perm.trans ?_ ((t.map b).cons _).symm)
  rw [List.map_cons,List.map_cons,List.map_congr_left (f:=a) (g:=b)
    (l:=(entries α).erase z) (fun i e => h i (((entries_unique α).mem_erase_iff.mp e).1))]
  exact .swap ..

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
