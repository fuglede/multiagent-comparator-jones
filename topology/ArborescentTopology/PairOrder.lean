import ArborescentTopology.GridVisits

/-!
# The cyclic successor on each nonempty component of a marked pair of circles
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

open Screen.Bracket Screen.Bracket.Model

variable {α β ι : Type} {S : Set Bool} {b : Bool} {g : α → Source} {π τ : Equiv.Perm α}

open CircuitOrder

def Follows (g : α → Source) (π : Equiv.Perm α) :=
  ∀ i, (g (π i)).1 = (g i).1 ∧ ∀ j, (g j).1 = (g i).1 →
    CircuitOrder.dist (g i).2 (g (π i)).2 ≤ CircuitOrder.dist (g i).2 (g j).2

theorem Follows.unique (h : Follows g π) (w : Follows g τ) (p : Function.Injective g) :
    π = τ := by
  ext i
  have a := congrArg phase (le_antisymm ((h i).2 _ (w i).1) ((w i).2 _ (h i).1))
  rw [CircuitOrder.value,CircuitOrder.value] at a
  exact p (Prod.ext ((h i).1.trans (w i).1.symm) (sub_left_inj.mp a))

theorem Follows.change (h : Follows g π) (f : β ≃ α) :
    Follows (g ∘ f) ((f.trans π).trans f.symm) := by
  intro i
  simp only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ⟨(h _).1,fun j => (h _).2 (f j)⟩

theorem Follows.single (h : Follows g π) (w : ∀ i, (g i).1 = b) :
    Next (Prod.snd ∘ g) π :=
  fun i j => (h i).2 j ((w j).trans (w i).symm)

theorem follows [Finite α] (p : Function.Injective g) : ∃ π, Follows g π := by
  have m (i : α) : ∃ k : α, (g k).1 = (g i).1 ∧ ∀ j, (g j).1 = (g i).1 →
      CircuitOrder.dist (g i).2 (g k).2 ≤ CircuitOrder.dist (g i).2 (g j).2 := by
    have : Nonempty {k // (g k).1 = (g i).1} := ⟨⟨i,rfl⟩⟩
    obtain ⟨k,w⟩ := Finite.exists_min
      (fun k : {k // (g k).1 = (g i).1} => CircuitOrder.dist (g i).2 (g k.val).2)
    exact ⟨k,k.prop,fun j a => w ⟨j,a⟩⟩
  choose f h using m
  have s : Function.Surjective f := by
    intro i
    have : Nonempty {k // (g k).1 = (g i).1} := ⟨⟨i,rfl⟩⟩
    obtain ⟨k,w⟩ := Finite.exists_min
      (fun k : {k // (g k).1 = (g i).1} => CircuitOrder.dist (g k.val).2 (g i).2)
    refine ⟨k.val,?_⟩
    have y := (h k.val).1.trans k.prop
    rcases ((h k.val).2 i k.prop.symm).eq_or_lt with t|t
    · have a := congrArg phase t
      rw [CircuitOrder.value,CircuitOrder.value] at a
      exact p (Prod.ext y (sub_left_inj.mp a))
    have l := w ⟨f k.val,y⟩
    have r := subtract t
    linarith [CircuitOrder.positive (g k.val).2 (g (f k.val)).2]
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr s,s⟩,h⟩

def order [Finite α] (g : α → Source) := if p : Function.Injective g then
  (follows p).choose else Equiv.refl _

theorem order_spec [Finite α] (p : Function.Injective g) : Follows g (order g) := by
  rw [order,dite_eq_left p]
  exact (follows p).choose_spec

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
