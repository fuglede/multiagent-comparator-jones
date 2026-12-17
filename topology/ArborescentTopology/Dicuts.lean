import ArborescentTopology.FeedbackRank

/-!
# Directed cuts and uncrossing of shores
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical

/-- Arcs point from `tail` to `head`. The last condition is weak connectivity. -/
structure Digraph (R E : Type) where
  tail : E → R
  head : E → R
  connected : ∀ U : Set R, (∀ e, tail e ∈ U ↔ head e ∈ U) → U.Nonempty → U = Set.univ


namespace Digraph

variable {R E ι : Type} {D : Digraph R E} {C : ι → Set R} {U V : Set R}
variable {e : E} {i j : ι}

def Down (D : Digraph R E) (U : Set R) := ∀ e, D.head e ∈ U → D.tail e ∈ U

def Shore (D : Digraph R E) (U : Set R) := D.Down U ∧ U.Nonempty ∧ U ≠ Set.univ

def Hit (D : Digraph R E) (U : Set R) (e : E) := D.tail e ∈ U ∧ D.head e ∉ U

theorem Shore.hit (b : D.Shore U) : ∃ e, D.Hit U e := by
  by_contra v
  exact b.2.2 (D.connected U (fun e => ⟨fun h => by_contra fun m => v ⟨e,h,m⟩,b.1 e⟩) b.2.1)

def Cross (U V : Set R) :=
  (U ∩ V).Nonempty ∧ U ∪ V ≠ Set.univ ∧ ¬ U ⊆ V ∧ ¬ V ⊆ U

def Nested (C : ι → Set R) := ∀ i j, ¬ Cross (C i) (C j)

theorem Cross.inter (h : Cross U V) (u : D.Shore U) (v : D.Shore V) :
    D.Shore (U ∩ V) :=
  ⟨fun e a => ⟨u.1 e a.1,v.1 e a.2⟩,h.1,fun k =>
    u.2.2 (Set.eq_univ_of_forall fun x => (show x ∈ U ∩ V by rw [k];trivial).1)⟩

theorem Cross.union (h : Cross U V) (u : D.Shore U) (v : D.Shore V) :
    D.Shore (U ∪ V) :=
  ⟨fun e a => a.imp (u.1 e) (v.1 e),u.2.1.mono Set.subset_union_left,h.2.1⟩

theorem Cross.ne (h : Cross (C i) (C j)) : i ≠ j := by
  rintro rfl
  exact h.2.2.1 (Set.Subset.refl _)

def usage (D : Digraph R E) [Fintype ι] (C : ι → Set R) (e : E) : ℕ :=
  ∑ i, if D.Hit (C i) e then 1 else 0

theorem indicator_pair (u : D.Down U) (v : D.Down V) (e : E) :
    (if D.Hit (U ∩ V) e then 1 else 0 : ℕ) + (if D.Hit (U ∪ V) e then 1 else 0) =
    (if D.Hit U e then 1 else 0) + (if D.Hit V e then 1 else 0) := by
  have a := u e
  have b := v e
  simp only [Hit,Set.mem_inter_iff,Set.mem_union]
  grind

theorem Cross.gain [Finite R] (h : Cross U V) :
    U.ncard ^ 2 + V.ncard ^ 2 < (U ∩ V).ncard ^ 2 + (U ∪ V).ncard ^ 2 := by
  have a := Set.ncard_lt_ncard (show U ∩ V ⊂ U from
    ⟨Set.inter_subset_left,fun d => h.2.2.1 (d.trans Set.inter_subset_right)⟩)
  have b := Set.ncard_lt_ncard (show U ∩ V ⊂ V from
    ⟨Set.inter_subset_right,fun d => h.2.2.2 (d.trans Set.inter_subset_left)⟩)
  have k := Set.ncard_union_add_ncard_inter U V
  nlinarith [Nat.mul_lt_mul_of_pos_left a (Nat.pos_of_ne_zero
    (by omega : (V.ncard - (U ∩ V).ncard) ≠ 0))]

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
