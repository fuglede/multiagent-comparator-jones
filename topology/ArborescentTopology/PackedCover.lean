import ArborescentTopology.DualFeedback

/-!
# A nested optimal packing in a graded digraph covers every arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical

namespace Digraph

variable {R E ι : Type} {D : Digraph R E} {C : ι → Set R} {U V : Set R}
variable {e : E} {i j : ι}

variable {S : Set E} [Fintype E] [Fintype ι]

theorem Packing.used (p : D.Packing ∅ C) (h : D.Meets ∅ S)
    (a : S.ncard = Fintype.card ι) (e : E) (d : e ∈ S) : ∃ i, D.Hit (C i) e := by
  choose v s t using fun i => h _ (p.1 i)
  let f (i) : S := ⟨v i,s i⟩
  have b : Function.Injective f := by
    intro i j m
    have q : v i = v j := congrArg Subtype.val m
    exact p.2 (v j) i j (q ▸ t i) (t j)
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at a
  obtain ⟨i,u⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨b,a.symm⟩).2 ⟨e,d⟩
  exact ⟨i,(show v i = e from congrArg Subtype.val u) ▸ t i⟩

def depth (C : ι → Set R) (x : R) : ℚ := ∑ i, if x ∈ C i then 1 else 0

omit [Fintype E] in
theorem Packing.difference (p : D.Packing ∅ C) (e : E) :
    depth C (D.tail e) - depth C (D.head e) = (D.usage C e : ℚ) := by
  unfold depth usage
  rw [← Finset.sum_sub_distrib,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := (p.1 i).1.1 e
  by_cases u : D.head e ∈ C i
  · simp [Hit,u,this u]
  by_cases v : D.tail e ∈ C i <;> simp [Hit,u,v]

theorem Packing.complete (p : D.Packing ∅ C) (h : D.Meets ∅ S)
    (a : S.ncard = Fintype.card ι) (f : R → ℚ) (w : ∀ e, f (D.head e) - f (D.tail e) = 1) :
    ∀ e, ∃ i, D.Hit (C i) e := by
  let g x := f x + depth C x
  have v (e) : g (D.head e) - g (D.tail e) = 1 - D.usage C e := by
    unfold g
    linarith [p.difference e,w e]
  have t (e) : g (D.tail e) ≤ g (D.head e) := by
    have l : (D.usage C e : ℚ) ≤ 1 := by exact_mod_cast p.usage_le e
    linarith [v e]
  intro e
  by_contra! r
  have u := v e
  rw [usage_zero.mpr r,Nat.cast_zero] at u
  let U := {x | g x ≤ g (D.tail e)}
  have k : D.Shore U := by
    refine ⟨fun i l => (t i).trans l,⟨D.tail e,le_refl (g (D.tail e))⟩,fun d => ?_⟩
    have : g (D.head e) ≤ g (D.tail e) := show D.head e ∈ U by rw [d];trivial
    linarith
  obtain ⟨j,s,l⟩ := h U ⟨k,fun _ m => m.elim⟩
  obtain ⟨i,b⟩ := p.used h a j s
  have m : (1:ℚ) ≤ D.usage C j := by exact_mod_cast (show 1 ≤ D.usage C j from usage_pos b)
  have y : g (D.tail j) ≤ g (D.tail e) := l.1
  have r : ¬ g (D.head j) ≤ g (D.tail e) := l.2
  linarith [v j]

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
