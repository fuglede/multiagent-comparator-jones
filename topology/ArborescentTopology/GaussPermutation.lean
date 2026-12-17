import ArborescentTopology.PlanParameter

/-!
# Relabeling components preserves the Gauss network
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

variable {π : Equiv.Perm Bool} {U : Set Bool} {e : α ≃ β}
    {f : α × Bool → Source} {t : β × Bool → Source} {c : α → Bool} {r : β → Bool}

def Renumbers (π : Equiv.Perm Bool) (f : α × Bool → Source) (t : β × Bool → Source)
    (e : α ≃ β) := ∀ i, t (label e i) = (π (f i).1,(f i).2)

def Renumbers.free (h : Renumbers π f t e) (l : ∀ i, i ∈ S ↔ π i ∈ U) :
    Free S f ≃ Free U t :=
  Equiv.subtypeEquiv π fun i => by
    refine and_congr (l i) ⟨?_,?_⟩
    · intro a y
      obtain ⟨x,rfl⟩ := (label e).surjective y
      rw [h]
      exact fun q => a _ (π.injective q)
    intro a x w
    have r := a (label e x)
    rw [h,w] at r
    exact r rfl

theorem Renumbers.rename [Fintype α] [Fintype β] (h : Renumbers π f t e)
    (p : Function.Injective f) (q : Function.Injective t) :
    ∀ i, label e ((order f).symm i) = (order t).symm (label e i) := by
  have v : Follows (t ∘ label e) (order f) := by
    intro i
    unfold Renumbers at h
    simp only [Function.comp_apply,h,Equiv.apply_eq_iff_eq]
    exact order_spec p i
  have u := v.unique ((order_spec q).change (label e)) (q.comp (label e).injective)
  intro i
  rw [u]
  simp

theorem Renumbers.move [Fintype α] [Fintype β] (m : Renumbers π f t e)
    (l : ∀ i, i ∈ S ↔ π i ∈ U) (p : Function.Injective f) (q : Function.Injective t)
    (w : ∀ i, c i = r (e i)) : Move (gauss S f c) (gauss U t r) := by
  let k := (label e).sumCongr (m.free l)
  have v (i) : Gate.map k (gateAt (sites S f i) (c i)) = gateAt (sites U t (e i)) (r (e i)) := by
    rw [w]
    cases r (e i) <;> simp only [gateAt,sites,Site.over,Site.under,Bool.false_eq_true,
      ite_false,ite_true,Gate.map,k,Equiv.sumCongr_apply,Sum.map_inl,m.rename p q] <;> rfl
  refine Move.rename k ?_
  have h := (enum_perm e).map (fun i => gateAt (sites U t i) (r i))
  rw [List.map_ofFn,List.map_ofFn] at h
  rw [List.map_ofFn]
  refine List.Perm.trans (List.Perm.of_eq ?_) h
  congr 1
  funext i
  exact v _

theorem gauss_directions [Fintype α] [Fintype β]
    (l : ∀ i, i ∈ S ↔ π i ∈ U) (p : Function.Injective f) (q : Function.Injective t)
    (w : ∀ i, c i = r (e i))
    (h : ∀ i, t (label e i) = (π (f i).1,turnBack b (f i).2)) :
    Move (gauss S f c) (gauss U t r) := by
  cases b
  · exact Renumbers.move (π:=π) (e:=e) h l p q w
  exact (gauss_reverse S p c).trans (Renumbers.move (π:=π) (e:=e) h l (rewind_inj.comp p) q w)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
