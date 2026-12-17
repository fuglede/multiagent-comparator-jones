import ArborescentTopology.GaussGates

/-!
# Opening the last edge of a circuit to form a balanced two-ended patch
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

def strandMap (f : α → β) : α × Bool → β × Bool := Prod.map f id

theorem strandMap_inj {f : α → β} (h : Function.Injective f) :
    Function.Injective (strandMap f) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  exact Prod.ext (h (Prod.mk.inj e).1) (Prod.mk.inj e).2

variable [Fintype α] {π : Equiv.Perm (α × Bool)} {y : α × Bool}

theorem gateList_split [Fintype β] {f : α → β} (h : Function.Injective f)
    (u v : β × Bool → ι) (c : β → Bool) :
    (gateList (u ∘ strandMap f) (v ∘ strandMap f) (c ∘ f) ++
      gateList (u ∘ strandMap (Subtype.val : Away f → β))
        (v ∘ strandMap (Subtype.val : Away f → β)) (c ∘ Subtype.val)).Perm
      (gateList u v c) := by
  have t := (entries_split h).map fun i =>
    gateAt ⟨u (i,false),u (i,true),v (i,false),v (i,true)⟩ (c i)
  rw [List.map_append,List.map_map,List.map_map] at t
  exact t

abbrev countVisits (α : Type) [Fintype α] := Fintype.card (α × Bool)

def insideName (ι : Type) (x : α × Bool) : ι ⊕ Fin (countVisits α) :=
  inr (Fintype.equivFin _ x)

def beforeCut (a : ι) (y x : α × Bool) : ι ⊕ Fin (countVisits α) :=
  if x = y then inl a else insideName ι x

def cutList (π : Equiv.Perm (α × Bool)) (y : α × Bool) (c : α → Bool)
    (a b : ι) : PatchList ι (countVisits α) :=
  .wire (insideName ι y) (inl b) ::
    gateList (beforeCut a y ∘ π.symm) (insideName ι) c

theorem cutList_plugs (π : Equiv.Perm (α × Bool)) (y : α × Bool) (c : α → Bool) (a b : ι) :
    plugs a b (cutList π y c false true) = cutList π y c a b := by
  have t : Sum.map (fun i => endAt i a b) id ∘ beforeCut false y = beforeCut a y := by
    funext x
    by_cases h : x = y <;> simp [beforeCut,h,insideName,endAt]
  rw [plugs,cutList,cutList,List.map_cons,gateList_map,← Function.comp_assoc,t]
  rfl

theorem cutList_single (π : Equiv.Perm (α × Bool)) (y : α × Bool) (c : α → Bool) :
    Single (cutList π y c false true) := by
  let a := beforeCut false y
  let v := insideName (α:=α) Bool
  have t := (entries_perm π.symm).map a
  rw [List.map_map] at t
  have k := entries_replace y a v (fun i h => by simp [a,v,beforeCut,h])
  have e : a y = inl false := by simp [a,beforeCut]
  rw [e] at k
  unfold Single Model.Balanced cutList
  simp only [List.flatMap_cons,Gate.enters,Gate.exits,List.cons_append,List.nil_append]
  refine .trans (.cons _ (.cons _ ((gateList_enters _ _ _).trans t))) ?_
  refine .trans (.cons _ k) (.trans (.swap ..) ?_)
  exact .cons _ (.cons _ (gateList_exits _ _ _).symm)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
