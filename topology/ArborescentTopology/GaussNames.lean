import ArborescentTopology.GaussOrder

/-!
# Changing crossing names and positions without changing the order of visits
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

variable {f : α × Bool → Source} {t : β × Bool → Source} {c : α → Bool} {r : β → Bool}

def label (e : α ≃ β) := e.prodCongr (Equiv.refl Bool)

def freeNames (S : Set Bool) (e : α ≃ β) (m : SameOrder f (t ∘ label e)) :
    Free S f ≃ Free S t :=
  Equiv.subtypeEquiv (Equiv.refl Bool) fun i => by
    refine and_congr_right (fun _ => ⟨?_,?_⟩)
    · intro a y
      have l := a ((label e).symm y)
      rw [m.1,Function.comp_apply,Equiv.apply_symm_apply] at l
      exact l
    intro a y
    rw [m.1]
    exact a _

theorem SameOrder.rename [Fintype α] [Fintype β] {e : α ≃ β} (m : SameOrder f (t ∘ label e))
    (p : Function.Injective f) (q : Function.Injective t) :
    ∀ i, label e ((order f).symm i) = (order t).symm (label e i) := by
  have v := m.equal p (q.comp (label e).injective)
  have w := (order_spec q).change (label e)
  rw [Follows.unique (order_spec (q.comp (label e).injective)) w
    (q.comp (label e).injective)] at v
  intro i
  rw [v]
  simp

theorem enum_perm [Fintype α] [Fintype β] (e : α ≃ β) :
    (List.ofFn (e ∘ (Fintype.equivFin α).symm)).Perm (List.ofFn (Fintype.equivFin β).symm) := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective
    (e.injective.comp (Fintype.equivFin α).symm.injective))
    (List.nodup_ofFn_ofInjective (Fintype.equivFin β).symm.injective)]
  intro y
  rw [List.mem_ofFn,List.mem_ofFn]
  exact ⟨fun _ => (Fintype.equivFin β).symm.surjective y,
    fun _ => (e.surjective.comp (Fintype.equivFin α).symm.surjective) y⟩

theorem gauss_move [Fintype α] [Fintype β] (S : Set Bool) {e : α ≃ β}
    (m : SameOrder f (t ∘ label e)) (p : Function.Injective f) (q : Function.Injective t)
    (w : ∀ i, c i = r (e i)) : Move (gauss S f c) (gauss S t r) := by
  let k := (label e).sumCongr (freeNames S e m)
  have v (i) : Gate.map k (gateAt (sites S f i) (c i)) = gateAt (sites S t (e i)) (r (e i)) := by
    rw [w]
    cases r (e i) <;> simp only [gateAt,sites,Site.over,Site.under,Bool.false_eq_true,
      ite_false,ite_true,Gate.map,k,Equiv.sumCongr_apply,Sum.map_inl,m.rename p q] <;> rfl
  refine Move.rename k ?_
  have h := (enum_perm e).map (fun i => gateAt (sites S t i) (r i))
  rw [List.map_ofFn,List.map_ofFn] at h
  rw [List.map_ofFn]
  refine List.Perm.trans (List.Perm.of_eq ?_) h
  congr 1
  funext i
  exact v _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
