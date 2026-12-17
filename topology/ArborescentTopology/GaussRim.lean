import ArborescentTopology.GaussExterior

/-!
# Reconstructing the edge names at all crossings on both sides of a cut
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

variable [Fintype α] [Fintype β] {f : α → β} {z : α × Bool → Source} {w : β × Bool → Source}
    {y : α × Bool} {c d : β → Bool}

def entryName (S : Set Bool) (f : α → β) (z : α × Bool → Source)
    (w : β × Bool → Source) (y : α × Bool) :=
  rimOf (runEdge S w f) (liftEdge S w ((order w).symm (strandMap f (order z y))))

theorem RunIn.interior (h : RunIn f z w y) (S) :
    reconnect (rimName (runEdge S w f) y) (runEdge S w f) (entryName S f z w y) y ∘
      (order z).symm = (liftEdge S w ∘ (order w).symm) ∘ strandMap f := by
  funext t
  obtain ⟨x,rfl⟩ := (order z).surjective t
  rw [Function.comp_apply,Equiv.symm_apply_apply,reconnect]
  split
  · rename_i e
    subst x
    exact h.enter (fun i a => (order z).injective (strandMap_inj h.inj a)) S
  rename_i e
  rw [Function.comp_apply,Function.comp_apply,← h.next _ e,Equiv.symm_apply_apply]
  rfl

def rimInput (S : Set Bool) (f : α → β) (w : β × Bool → Source) (j : Away f × Bool) :=
  rimOf (runEdge S w f) (liftEdge S w ((order w).symm (strandMap Subtype.val j)))

def rimOutput (S : Set Bool) (f : α → β) (w : β × Bool → Source) (j : Away f × Bool) :=
  rimOf (runEdge S w f) (liftEdge S w (strandMap Subtype.val j))

theorem RunIn.input (h : RunIn f z w y) (S) :
    rimName (runEdge S w f) y ∘ rimInput S f w =
      (liftEdge S w ∘ (order w).symm) ∘ strandMap (Subtype.val : Away f → β) := by
  funext j
  apply h.enter
  intro i t
  exact False.elim (j.1.prop ⟨(order z i).1,congrArg Prod.fst t⟩)

omit [Fintype β] in
theorem rim_output (S : Set Bool) (w : β × Bool → Source) (f : α → β) (y : α × Bool) :
    rimName (runEdge S w f) y ∘ rimOutput S f w =
      liftEdge S w ∘ strandMap (Subtype.val : Away f → β) := by
  funext j
  apply rim_recover
  intro i t
  have a : strandMap f i = strandMap (Subtype.val : Away f → β) j := inl_injective t
  exact False.elim (j.1.prop ⟨i.1,congrArg Prod.fst a⟩)

def exteriorGates (S : Set Bool) (w : β × Bool → Source) (f : α → β) (c : β → Bool) :=
  gateList (rimInput S f w) (rimOutput S f w) (c ∘ Subtype.val)

theorem exterior_eq (S : Set Bool) (w : β × Bool → Source) (h : ∀ i, i ∉ range f → c i = d i) :
    exteriorGates S w f c = exteriorGates S w f d := by
  have t : c ∘ (Subtype.val : Away f → β) = d ∘ Subtype.val := funext fun i => h i.val i.prop
  rw [exteriorGates,exteriorGates,t]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
