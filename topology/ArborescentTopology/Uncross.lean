import ArborescentTopology.Dicuts

/-!
# Uncrossing a finite family while preserving all arc loads

The finite min-max proof follows the strategy in O. Moles Gené,
*Woodall's Conjecture and the Lucchesi-Younger Theorem*, Chapter 2.
The coloring step is proved separately by counting larger shores.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical

namespace Digraph

variable {R E ι : Type} {D : Digraph R E} {C : ι → Set R} {U V : Set R}
variable {e : E} {i j : ι}

variable [Fintype ι]

theorem sum_replace (f g : ι → ℕ) (u : i ≠ j) (h : ∀ a, a ≠ i → a ≠ j → g a = f a) :
    (∑ a, g a) + (f i + f j) = (∑ a, f a) + (g i + g j) := by
  let s := (Finset.univ.erase i).erase j
  have t (r : ι → ℕ) : ∑ a ∈ s, r a + (r i + r j) = ∑ a, r a := by
    have d := Finset.sum_erase_add (Finset.univ.erase i) r
      (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨u.symm,Finset.mem_univ _⟩)
    have k := Finset.sum_erase_add Finset.univ r (Finset.mem_univ i)
    unfold s
    omega
  have e : ∑ a ∈ s, g a = ∑ a ∈ s, f a := by
    apply Finset.sum_congr rfl
    intro a b
    obtain ⟨p,q⟩ := Finset.mem_erase.mp b
    exact h a (Finset.mem_erase.mp q).1 p
  rw [← t g,← t f,e]
  omega

variable [Finite R]

theorem improve (a : ∀ i, D.Shore (C i)) (h : Cross (C i) (C j)) :
    ∃ B : ι → Set R, (∀ i, D.Shore (B i)) ∧ D.usage B = D.usage C ∧
      (∑ k, (C k).ncard ^ 2) < ∑ k, (B k).ncard ^ 2 := by
  let B k := if k = i then C i ∩ C j else if k = j then C i ∪ C j else C k
  have p : B i = C i ∩ C j := by simp [B]
  have q : B j = C i ∪ C j := by simp [B,h.ne.symm]
  have t (k) (u : k ≠ i) (v : k ≠ j) : B k = C k := by simp [B,u,v]
  refine ⟨B,fun k => ?_,?_,?_⟩
  · by_cases s : k = i
    · rw [s,p];exact h.inter (a i) (a j)
    by_cases b : k = j
    · rw [b,q];exact h.union (a i) (a j)
    rw [t _ s b]
    exact a k
  · ext e
    let r (U) : ℕ := if D.Hit U e then 1 else 0
    have d := sum_replace (fun k => r (C k)) (fun k => r (B k)) h.ne
      (fun _ u v => congrArg r (t _ u v))
    rw [p,q,show r (C i ∩ C j) + r (C i ∪ C j) = r (C i) + r (C j) from
      indicator_pair (a i).1 (a j).1 e] at d
    exact Nat.add_right_cancel d
  let r (U : Set R) := U.ncard ^ 2
  have d := sum_replace (fun k => r (C k)) (fun k => r (B k)) h.ne
    (fun _ u v => congrArg r (t _ u v))
  rw [p,q] at d
  unfold r at d
  have := h.gain
  omega

theorem uncross (a : ∀ i, D.Shore (C i)) :
    ∃ B : ι → Set R, (∀ i, D.Shore (B i)) ∧ D.usage B = D.usage C ∧ Nested B := by
  let T := {B : ι → Set R | (∀ i, D.Shore (B i)) ∧ D.usage B = D.usage C}
  have : Nonempty T := ⟨C,a,rfl⟩
  obtain ⟨B,k⟩ := Finite.exists_max (fun B : T => ∑ i, (B.val i).ncard ^ 2)
  refine ⟨B.val,B.prop.1,B.prop.2,fun i j h => ?_⟩
  obtain ⟨Y,b,q,t⟩ := improve B.prop.1 h
  exact t.not_ge (k ⟨Y,b,q.trans B.prop.2⟩)

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
