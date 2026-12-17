import ArborescentTopology.MarkMotion

/-!
# Two-component Gauss data with horizontal and vertical visits distinguished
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

structure Plan (α : Type) where
  atMark : α × Bool → Source
  inj : Function.Injective atMark
  east : α → Bool
  north : α → Bool
  over : α → Bool

namespace Plan

def positive (D : Plan α) (a : α) := decide (D.east a = D.north a)

def signAt (D : Plan α) (a : α) := !(D.positive a ^^ D.over a)

abbrev Retained (D : Plan α) (S : Set Bool) :=
  {a : α // (D.atMark (a,false)).1 ∈ S ∧ (D.atMark (a,true)).1 ∈ S}

def sub (D : Plan α) (S : Set Bool) : D.Retained S × Bool → Source :=
  D.atMark ∘ strandMap Subtype.val

def paired (D : Plan α) (S : Set Bool) : D.Retained S × Bool → Source :=
  D.sub S ∘ sides (fun a => D.positive a.val)

theorem sub_inj (D : Plan α) (S) : Function.Injective (D.sub S) :=
  D.inj.comp (strandMap_inj Subtype.val_injective)

theorem paired_inj (D : Plan α) (S) : Function.Injective (D.paired S) :=
  (D.sub_inj _).comp (sides _).injective

theorem paired_side (D : Plan α) (S) (x : D.Retained S × Bool) : (D.paired S x).1 ∈ S := by
  suffices t : ∀ y, (D.sub S y).1 ∈ S from t _
  rintro ⟨a,_|_⟩
  · exact a.prop.1
  exact a.prop.2

variable [Fintype α]

def networkAt (D : Plan α) (S) := gauss S (D.paired S) (fun a => D.signAt a.val)

theorem at_one (D : Plan α) (S : Set Bool) (b : Bool) (w : S = {b}) :
    (D.networkAt S).value 1 = 2 := by
  let z := D.paired S
  have t : ∀ i, (z i).1 = b := fun i =>
    mem_singleton_iff.mp (w ▸ D.paired_side S i)
  have e := gauss_one (z:=z) t (D.paired_inj S) (fun a => D.signAt a.val)
  unfold networkAt
  exact (congrArg (fun U => (gauss U z (fun a => D.signAt a.val)).value 1) w).trans e

def pair (D : Plan α) : PairData :=
  ⟨D.networkAt univ,fun b => D.networkAt {b},fun b => D.at_one _ b rfl⟩

end Plan

structure Matches (D : Plan α) (P : Index N → Space) (e : α ≃ Cross P univ) : Prop where
  cyclic : SameOrder D.atMark (visit ∘ label e)
  directed : ∀ i, D.positive i = forward P (e i).val
  signed : ∀ i, D.signAt i = signs P (e i).val

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
