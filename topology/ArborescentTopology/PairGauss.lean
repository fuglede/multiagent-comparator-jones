import ArborescentTopology.PairOrder

/-!
# A crossing network for a pair or either sublink, including free components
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

/- The order on the two arguments of a site is fixed so that putting
the first one above the second gives a positive crossing. -/
variable {z : α × Bool → Source} {c : α → Bool}

def sides (c : α → Bool) : Equiv.Perm (α × Bool) :=
  { toFun := fun p => (p.1,p.2 ^^ !(c p.1))
    invFun := fun p => (p.1,p.2 ^^ !(c p.1))
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp }

abbrev Free (S : Set Bool) (z : α × Bool → Source) :=
  {i : Bool // i ∈ S ∧ ∀ v, (z v).1 ≠ i}

abbrev Edges (S : Set Bool) (z : α × Bool → Source) := (α × Bool) ⊕ Free S z

def gateAt (p : Site ι) (c : Bool) : Gate ι := if c then p.over else p.under

variable [Fintype α]

def sites (S : Set Bool) (z : α × Bool → Source) (i : α) : Site (Edges S z) :=
  ⟨.inl ((order z).symm (i,false)),.inl ((order z).symm (i,true)),
    .inl (i,false),.inl (i,true)⟩

abbrev edgeFintype (S : Set Bool) (z : α × Bool → Source) : Fintype (Edges S z) := inferInstance

def gauss (S : Set Bool) (z : α × Bool → Source) (c : α → Bool) : Network :=
  @network (Edges S z) (edgeFintype S z) (List.ofFn fun i =>
    gateAt (sites S z ((Fintype.equivFin α).symm i)) (c ((Fintype.equivFin α).symm i)))

omit [Fintype α] in
theorem no_free (h : ∀ v, (z v).1 = b) (w : Nonempty α) : IsEmpty (Free {b} z) := by
  obtain ⟨a⟩ := w
  exact ⟨fun i => i.prop.2 (a,false) ((h _).trans (mem_singleton_iff.mp i.prop.1).symm)⟩

theorem gauss_empty [IsEmpty α] (z : α × Bool → Source) (c : α → Bool) (b : Bool) :
    Move (gauss {b} z c) (network Unit []) := by
  have : Unique (Free {b} z) :=
    ⟨⟨⟨b,mem_singleton _,fun i => isEmptyElim i.1⟩⟩,fun i => Subtype.ext i.prop.1⟩
  refine @Move.rename _ _ (edgeFintype {b} z) _ _ _ ((Equiv.emptySum _ _).trans (Equiv.ofUnique _ _)) ?_
  simp

def visitNames (c : α → Bool) : Visit (Fintype.card α) ≃ α × Bool :=
  ((Fintype.equivFin α).symm.prodCongr (Equiv.refl Bool)).trans (sides c)

def gaussCycle (z : α × Bool → Source) (c : α → Bool) : Equiv.Perm (Visit (Fintype.card α)) :=
  ((visitNames c).trans (order z)).trans (visitNames c).symm

def gaussSigns (c : α → Bool) := c ∘ (Fintype.equivFin α).symm

theorem gauss_knot (h : ∀ v, (z v).1 = b) (c : α → Bool) :
    Move (gauss {b} z c) (ofVisits (gaussCycle z c) (gaussSigns c)) := by
  rw [ofVisits]
  split
  · rename_i e
    have := Fintype.card_eq_zero_iff.mp e
    exact gauss_empty _ _ _
  rename_i e
  have := no_free h (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero e))
  refine @Move.rename _ _ (edgeFintype {b} z) _ _ _ ((Equiv.sumEmpty _ _).trans (visitNames c).symm) ?_
  rw [List.map_ofFn]
  apply List.Perm.of_eq
  congr 1
  funext i
  have a (k : Bool) : (visitNames c) (i,k) =
      ((Fintype.equivFin α).symm i,k ^^ !(c ((Fintype.equivFin α).symm i))) := rfl
  have j (k : Bool) : (visitNames c).symm ((Fintype.equivFin α).symm i,k) =
      (i,k ^^ !(c ((Fintype.equivFin α).symm i))) := by
    rw [Equiv.symm_apply_eq,a]
    simp
  simp only [Function.comp_apply,gateAt,sites,gaussCycle,gaussSigns,Equiv.symm_trans,Equiv.trans_apply,
    Equiv.symm_symm,a]
  cases l : c ((Fintype.equivFin α).symm i) <;>
    simp [Site.under,Site.over,Gate.map,j,l]

theorem gauss_cyclic (h : ∀ v, (z v).1 = b) (p : Function.Injective z) (c : α → Bool) :
    Cyclic (gaussCycle z c) := by
  have t := (order_spec p).change (visitNames c)
  have f (i) : ((z ∘ visitNames c) i).1 = b := h _
  have g : Function.Injective (Prod.snd ∘ z ∘ visitNames c) := by
    intro i j w
    exact (visitNames c).injective (p (Prod.ext ((f i).trans (f j).symm) w))
  exact fun _ => (t.single f).all g

theorem gauss_one (h : ∀ v, (z v).1 = b) (p : Function.Injective z) (c : α → Bool) :
    (gauss {b} z c).value 1 = 2 := by
  rw [(gauss_knot h c).value one_ne_zero]
  exact cyclic_one (gauss_cyclic h p c) _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
