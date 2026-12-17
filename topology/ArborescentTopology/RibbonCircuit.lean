import ArborescentTopology.RibbonStep

/-!
# Propagating a cap all the way around a cut circuit
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

structure Spine (o : ι × Bool → Option (ι × Bool)) (a : ι × Bool) : Prop where
  first : ∀ i, o i ≠ some a
  inj : Function.Injective o
  single : ∀ T : Set (ι × Bool), a ∈ T → (∀ v ∈ T, ∀ w, o v = some w → w ∈ T) → T = univ

variable {o : ι × Bool → Option (ι × Bool)} {a w : ι × Bool} {S : Set (ι × Bool)}

structure Progress (o : ι × Bool → Option (ι × Bool)) (a : ι × Bool)
    (S : Set (ι × Bool)) (w : ι × Bool) : Prop where
  ready : Ready o S w
  starts : a ∈ Insert.insert w S
  closed : ∀ i ∈ S, ∀ j, o i = some j → j ∈ Insert.insert w S
  comes : ∀ i ∈ Insert.insert w S, i = a ∨ ∃ j ∈ S, o j = some i

theorem Spine.start (h : Spine o a) : Progress o a ∅ a := by
  refine ⟨⟨by simp,fun i e => (h.first i e).elim⟩,by simp,by simp,?_⟩
  simp

theorem Spine.next {u} (h : Spine o a) (t : Progress o a S w) (e : o w = some u) :
    Progress o a (Insert.insert w S) u := by
  have v : u ∉ Insert.insert w S := by
    intro k
    rcases t.comes u k with rfl|⟨j,l,b⟩
    · exact h.first _ e
    exact t.ready.1 ((h.inj (b.trans e.symm)) ▸ l)
  have f : ∀ i, o i = some u → i ∈ Insert.insert w S := fun i b =>
    mem_insert_iff.mpr (.inl (h.inj (b.trans e.symm)))
  refine ⟨⟨v,f⟩,mem_insert_of_mem _ t.starts,?_,?_⟩
  · intro j g y l
    rcases mem_insert_iff.mp g with rfl|k
    · exact mem_insert_iff.mpr (.inl (Option.some.inj (l.symm.trans e)))
    exact mem_insert_of_mem _ (t.closed _ k _ l)
  intro j g
  rcases mem_insert_iff.mp g with rfl|k
  · exact .inr ⟨w,mem_insert _ _,e⟩
  exact (t.comes _ k).imp_right fun ⟨i,l,b⟩ => ⟨i,mem_insert_of_mem _ l,b⟩

theorem Spine.stop (h : Spine o a) (t : Progress o a S w) (e : o w = none) :
    Insert.insert w S = univ := by
  apply h.single _ t.starts
  intro j g y l
  rcases mem_insert_iff.mp g with rfl|k
  · rw [e] at l
    contradiction
  exact t.closed _ k _ l

variable [DecidableEq ι] [Fintype α] [Fintype ι] {Q : ι → Block α}

theorem Spine.reduce {S : Set (ι × Bool)} {w : ι × Bool} (h : Spine o a) (k : ∀ i, Sliding (Q i)) (z : Pair α)
    (t : Progress o a S w) :
    partialSum Q z o S (some w) = (Fintype.card α:ℝ) := by
  rw [t.ready.step k z]
  cases e : o w with
  | none => rw [h.stop t e,finished]
  | some u => exact h.reduce k z (h.next t e)
termination_by Nat.card (ι × Bool) - S.ncard
decreasing_by
  have b := ncard_le_card (Insert.insert w S)
  rw [ncard_insert_of_notMem t.ready.1] at b ⊢
  omega

def capped (Q : ι → Block α) (o : ι × Bool → Option (ι × Bool)) (a : ι × Bool) :=
  ∑ f : Option (ι × Bool) → Pair α, cup (f (some a)) *
    (∏ i, Q i (f (some (i,false))) (f (some (i,true))) (f (o (i,false))) (f (o (i,true)))) *
    cup (f none)

theorem Spine.capped (h : Spine o a) (k : ∀ i, Sliding (Q i)) :
    Ribbon.capped Q o a = (Fintype.card α:ℝ) := by
  rcases isEmpty_or_nonempty α with e|b
  · have : IsEmpty (Option (ι × Bool) → Pair α) := ⟨fun f => isEmptyElim (f none).1⟩
    simp [Ribbon.capped]
  obtain ⟨b⟩ := b
  simpa only [Ribbon.capped,partialSum,factor,tile,notMem_empty,decide_false,ite_false,
    Bool.false_eq_true] using h.reduce k (b,b) h.start

theorem Spine.double (h : Spine o a) (k : Palette x α) (s : ι → Bool) :
    Ribbon.capped (α:=α) (fun i => doubled x (s i)) o a = delta x := by
  rw [k.size,h.capped (fun _ => doubled_slides k _)]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
