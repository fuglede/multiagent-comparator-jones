import ArborescentTopology.GaussClosure

/-!
# The exterior edge names and the single exit from a run of crossings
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

variable [Fintype α] {π : Equiv.Perm (α × Bool)} {y : α × Bool}
    {o : ι → κ} {u : α × Bool → κ} {a d : ι}

abbrev Rim (u : α × Bool → κ) := Away u ⊕ Unit

def rimName (u : α × Bool → κ) (y : α × Bool) : Rim u → κ
  | inl t => t.val
  | inr _ => u y

def rimOf (u : α × Bool → κ) (k : κ) : Rim u :=
  if h : k ∈ range u then inr () else inl ⟨k,h⟩

omit [Fintype α] in
theorem rim_common (h : Function.Injective u) (y : α × Bool) :
    OneEdge (rimName u y) u (inr ()) y := by
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg inl (Subtype.ext e)
    · exact False.elim (a.prop ⟨y,e.symm⟩)
    · exact False.elim (b.prop ⟨y,e⟩)
    exact congrArg inr (Subsingleton.elim _ _)
  · exact h
  · rintro (a|a) j
    · exact iff_of_false (fun t => a.prop ⟨j,t.symm⟩) (by simp)
    simp [rimName,h.eq_iff,eq_comm]
  intro k
  by_cases t : k ∈ range u
  · exact .inr t
  exact .inl ⟨inl ⟨k,t⟩,rfl⟩

theorem rim_recover {x : κ} (h : ∀ j, u j = x → j = y) : rimName u y (rimOf u x) = x := by
  unfold rimOf
  split
  · rename_i r
    obtain ⟨j,e⟩ := r
    rw [← h j e]
    exact e
  rfl

variable [Fintype β] {f : α → β} {z : α × Bool → Source} {w : β × Bool → Source}

structure RunIn (f : α → β) (z : α × Bool → Source) (w : β × Bool → Source)
    (y : α × Bool) : Prop where
  inj : Function.Injective f
  next : ∀ x, x ≠ y → order w (strandMap f x) = strandMap f (order z x)

def runEdge (S : Set Bool) (w : β × Bool → Source) (f : α → β) : α × Bool → Edges S w :=
  liftEdge S w ∘ strandMap f

omit [Fintype α] [Fintype β] in
theorem runEdge_inj (S : Set Bool) (w : β × Bool → Source) (h : Function.Injective f) :
    Function.Injective (runEdge S w f) := inl_injective.comp (strandMap_inj h)

theorem RunIn.enter (h : RunIn f z w y) {j : β × Bool}
    (a : ∀ x, strandMap f (order z x) = j → x = y) (S) :
    rimName (runEdge S w f) y (rimOf (runEdge S w f) (liftEdge S w ((order w).symm j))) =
      liftEdge S w ((order w).symm j) := by
  apply rim_recover
  intro x e
  by_contra v
  have t : strandMap f x = (order w).symm j := inl_injective e
  exact v (a x ((h.next x v).symm.trans ((order w).eq_symm_apply.mp t)))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
