import ArborescentTopology.GaussParts

/-!
# Incoming and outgoing edge lists for arbitrary signed crossings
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

variable [Fintype α] {c : α → Bool}

def gateList (u v : α × Bool → ι) (c : α → Bool) :=
  (entries α).map fun i => gateAt ⟨u (i,false),u (i,true),v (i,false),v (i,true)⟩ (c i)

theorem gateList_map (u v : α × Bool → ι) (c : α → Bool) (f : ι → κ) :
    (gateList u v c).map (Gate.map f) = gateList (f ∘ u) (f ∘ v) c := by
  rw [gateList,gateList,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  cases c i <;> rfl

theorem gateList_real (u v : α × Bool → ι) (c : α → Bool) :
    crossingsOnly (gateList u v c) = gateList u v c := by
  rw [crossingsOnly,List.filter_eq_self]
  intro y h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  cases c i <;> rfl

theorem gateList_tied (u v : α × Bool → ι) (c : α → Bool) (g : ι → κ) :
    Tied (gateList u v c) g := by
  intro a b h
  obtain ⟨i,_,t⟩ := List.mem_map.mp h
  cases d : c i <;> rw [d] at t <;> contradiction

theorem gateList_enters (u v : α × Bool → ι) (c : α → Bool) :
    ((gateList u v c).flatMap Gate.enters).Perm ((entries (α × Bool)).map u) := by
  refine List.Perm.trans ?_ ((entries_pair α).map u)
  rw [gateList,List.flatMap_map,List.map_flatMap]
  apply List.Perm.flatMap_left
  intro i _
  cases c i
  · exact .swap ..
  exact .refl _

theorem gateList_exits (u v : α × Bool → ι) (c : α → Bool) :
    ((gateList u v c).flatMap Gate.exits).Perm ((entries (α × Bool)).map v) := by
  refine List.Perm.trans ?_ ((entries_pair α).map v)
  rw [gateList,List.flatMap_map,List.map_flatMap]
  apply List.Perm.flatMap_left
  intro i _
  cases c i
  · exact .swap ..
  exact .refl _

def liftEdge (S : Set Bool) (z : α × Bool → Source) : α × Bool → Edges S z := inl

theorem gauss_gates (S : Set Bool) (z : α × Bool → Source) (c) :
    gauss S z c = network (Edges S z)
      (gateList (liftEdge S z ∘ (order z).symm) (liftEdge S z) c) := by
  rw [gateList,entries,List.map_ofFn]
  rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
