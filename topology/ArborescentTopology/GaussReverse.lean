import ArborescentTopology.GridAttachments

/-!
# Simultaneously reversing both component traversals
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

def rewind (x : Source) : Source := (x.1,-x.2)

theorem rewind_inj : Function.Injective rewind := by
  intro x y h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  exact Prod.ext a (neg_injective b)

theorem reverse_dist (x y : Angle) :
    CircuitOrder.dist (-x) (-y) = CircuitOrder.dist y x := by
  simp only [CircuitOrder.dist,neg_sub_neg]

theorem Follows.rewind (h : Follows g π) : Follows (Sampling.rewind ∘ g) π.symm := by
  intro i
  have t := h (π.symm i)
  rw [π.apply_symm_apply] at t
  refine ⟨t.1.symm,?_⟩
  intro j u
  change (g j).1 = (g i).1 at u
  simp only [Function.comp_apply,Sampling.rewind,reverse_dist]
  by_contra! w
  have f : CircuitOrder.dist (g (π.symm i)).2 (g j).2 =
      CircuitOrder.dist (g (π.symm i)).2 (g i).2 - CircuitOrder.dist (g j).2 (g i).2 := by
    refine CircuitOrder.unique (sub_pos.mpr w)
      (by linarith [CircuitOrder.bounded (g (π.symm i)).2 (g i).2,
        CircuitOrder.positive (g j).2 (g i).2]) ?_
    change phase _ - phase _ = _
    rw [CircuitOrder.value,CircuitOrder.value]
    abel
  linarith [t.2 _ (u.trans t.1),CircuitOrder.positive (g j).2 (g i).2]

theorem order_rewind [Finite α] (p : Function.Injective g) :
    order (rewind ∘ g) = (order g).symm :=
  (order_spec (rewind_inj.comp p)).unique (order_spec p).rewind (rewind_inj.comp p)

variable {f : α × Bool → Source} {t : β × Bool → Source} {c : α → Bool} {r : β → Bool}

def rewindFree (S : Set Bool) (f : α × Bool → Source) : Free S f ≃ Free S (rewind ∘ f) :=
  Equiv.refl _

theorem gauss_reverse [Fintype α] (S : Set Bool) (p : Function.Injective f) (c : α → Bool) :
    Move (gauss S f c) (gauss S (rewind ∘ f) c) := by
  let k : Edges S f ≃ Edges S (rewind ∘ f) := (order f).sumCongr (rewindFree S f)
  have u (a) : k (.inl a) = .inl (order f a) := rfl
  have v (i) : Gate.map k (gateAt (sites S f i) (c i)) =
      (gateAt (sites S (rewind ∘ f) i) (c i)).reverse := by
    cases c i <;> simp [gateAt,sites,Site.over,Site.under,Gate.map,u,order_rewind p,Gate.reverse]
  unfold gauss
  refine Move.trans (.rename k ?_) (.reverse _)
  rw [List.map_ofFn,List.map_ofFn]
  apply List.Perm.of_eq
  congr 1
  funext i
  exact v _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
