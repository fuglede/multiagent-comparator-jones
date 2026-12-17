import ArborescentTopology.ShoreOrder

/-!
# Coloring a nested family at its maximum arc load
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

theorem usage_eq (D : Digraph R E) (C : ι → Set R) (e : E) :
    D.usage C e = {i | D.Hit (C i) e}.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  rfl

theorem Nested.lower (b : Nested C) (a : ∀ i, D.Shore (C i)) (h : D.Hit (C i) e) :
    {j | D.head e ∈ C j}.ncard < (upperSet C i).ncard := by
  refine Set.ncard_lt_ncard ⟨?_,fun l =>
    h.2 (l (show i ∈ upperSet C i from .inl (Later.refl C i)))⟩
  intro j u
  have y : D.head e ∈ C j := u
  have d : ¬ C j ⊆ C i := fun v => h.2 (v y)
  apply or_iff_not_imp_right.mpr
  intro q
  exact ⟨by
    by_contra v
    exact b i j ⟨⟨_,h.1,(a j).1 e y⟩,q,v,d⟩,fun p => (d p).elim⟩

theorem upper (h : D.Hit (C i) e) :
    (upperSet C i).ncard ≤ {j | D.head e ∈ C j}.ncard + D.usage C e := by
  rw [usage_eq]
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le _ _)
  rintro j (v|v)
  · exact or_iff_not_imp_left.mpr fun k => ⟨v.1 h.1,k⟩
  exact .inl ((show D.head e ∈ C i ∪ C j by rw [v];trivial).resolve_left h.2)

variable {m : ℕ}

/-- The scores on every arc are distinct integers lying in a single
interval of length equal to its load. Reduce their values modulo the capacity. -/
theorem Nested.color (b : Nested C) (a : ∀ i, D.Shore (C i)) (p : ∀ _ : ι, 0 < m)
    (u : ∀ e, D.usage C e ≤ m) :
    ∃ c : ι → Fin m, ∀ e i j, D.Hit (C i) e → D.Hit (C j) e → c i = c j → i = j := by
  refine ⟨fun i => ⟨(upperSet C i).ncard % m,Nat.mod_lt _ (p i)⟩,?_⟩
  intro e i j h l v
  have d : (upperSet C i).ncard ≡ (upperSet C j).ncard [MOD m] := congrArg Fin.val v
  have f := upper h
  have g := upper l
  have q := b.lower a l
  have r := b.lower a h
  have := u e
  by_contra t
  exact b.score_distinct h l a t (le_antisymm (d.le_of_lt_add (by omega))
    (d.symm.le_of_lt_add (by omega)))

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
