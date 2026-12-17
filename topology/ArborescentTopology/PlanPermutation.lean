import ArborescentTopology.GaussPermutation

/-!
# Changing both directions of travel together preserves a sublink reading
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

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

variable {D : Plan α} {E : Plan β} {L : Source → Space}

variable {U : Set Bool}

namespace Plan

def retainedChange (D : Plan α) (v) (l : ∀ i, i ∈ S ↔ π i ∈ U) :
    (D.change π v).Retained S ≃ D.Retained U :=
  Equiv.subtypeEquiv (Equiv.refl α) fun i => by
    change (_ ∈ S ∧ _ ∈ S) ↔ (D.atMark (i,false)).1 ∈ U ∧ (D.atMark (i,true)).1 ∈ U
    simp only [change,Function.comp_apply,undo,relabel,byCircle,l,Equiv.apply_symm_apply]

theorem same_direction (h : ∀ i ∈ S, v i = b) (a : (D.change π v).Retained S) :
    (D.change π v).positive a.val = D.positive a.val := by
  have p := h _ a.prop.1
  have q := h _ a.prop.2
  simp only [positive,change,Function.comp_apply] at p q ⊢
  cases b <;> simp [p,q]

theorem same_sign (h : ∀ i ∈ S, v i = b) (a : (D.change π v).Retained S) :
    (D.change π v).signAt a.val = D.signAt a.val := by
  rw [signAt,same_direction h a]
  rfl

theorem sublabels (D : Plan α) (v) (l : ∀ i, i ∈ S ↔ π i ∈ U)
    (x : (D.change π v).Retained S × Bool) :
    D.sub U (label (D.retainedChange v l) x) =
      relabel π v ((D.change π v).sub S x) :=
  (relabel_undo π v _).symm

theorem same_labels (D : Plan α) (l : ∀ i, i ∈ S ↔ π i ∈ U) (h : ∀ i ∈ S, v i = b)
    (x : (D.change π v).Retained S × Bool) :
    D.paired U (label (D.retainedChange v l) x) =
      relabel π v ((D.change π v).paired S x) := by
  let k := sides (fun a : (D.change π v).Retained S => (D.change π v).positive a.val)
  have w : sides (fun a : D.Retained U => D.positive a.val) (label (D.retainedChange v l) x) =
      label (D.retainedChange v l) (k x) := by
    apply Prod.ext
    · rfl
    change (x.2 ^^ !(D.positive x.1.val)) = (x.2 ^^ !((D.change π v).positive x.1.val))
    rw [same_direction h]
  rw [paired,Function.comp_apply,w]
  exact D.sublabels v l (k x)

theorem change_move [Fintype α] (D : Plan α) (l : ∀ i, i ∈ S ↔ π i ∈ U)
    (h : ∀ i ∈ S, v i = b) :
    Move ((D.change π v).networkAt S) (D.networkAt U) := by
  refine gauss_directions (e:=D.retainedChange v l) (b:=b) l ((D.change π v).paired_inj _)
    (D.paired_inj _) (fun i => same_sign h i) (fun i => ?_)
  rw [D.same_labels l h]
  exact Prod.ext rfl (congrArg (fun u => turnBack u ((D.change π v).paired S i).2)
    (h _ ((D.change π v).paired_side S i)))

end Plan

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
