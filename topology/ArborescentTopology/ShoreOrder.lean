import ArborescentTopology.Uncross

/-!
# Ordering the shores using an arc, with a global score for every shore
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

/-- Ties between identical shores are broken by numbering the family. -/
def Later (C : ι → Set R) (i j : ι) :=
  C i ⊆ C j ∧ (C j ⊆ C i → Fintype.equivFin ι i ≤ Fintype.equivFin ι j)

theorem Later.refl (C : ι → Set R) (i) : Later C i i := ⟨Set.Subset.refl _,fun _ => le_rfl⟩

theorem Later.trans {k} (p : Later C i j) (q : Later C j k) : Later C i k :=
  ⟨p.1.trans q.1,fun v => (p.2 (q.1.trans v)).trans (q.2 (v.trans p.1))⟩

theorem Later.unique (p : Later C i j) (q : Later C j i) : i = j :=
  (Fintype.equivFin ι).injective (le_antisymm (p.2 q.1) (q.2 p.1))

theorem Nested.compare (b : Nested C) (h : D.Hit (C i) e) (l : D.Hit (C j) e) :
    Later C i j ∨ Later C j i := by
  by_cases a : C i ⊆ C j
  · by_cases t : C j ⊆ C i
    · exact (le_total (Fintype.equivFin ι i) (Fintype.equivFin ι j)).imp
        (fun m => ⟨a,fun _ => m⟩) (fun m => ⟨t,fun _ => m⟩)
    exact .inl ⟨a,fun v => (t v).elim⟩
  apply Or.inr
  refine ⟨?_,fun v => (a v).elim⟩
  intro x r
  by_contra v
  refine b i j ⟨⟨_,h.1,l.1⟩,fun w => ?_,a,fun f => v (f r)⟩
  exact (show D.head e ∈ C i ∪ C j by rw [w];trivial).elim h.2 l.2

def upperSet (C : ι → Set R) (i : ι) :=
  {j | Later C i j ∨ C i ∪ C j = Set.univ}

theorem Nested.score_lt (b : Nested C) (h : D.Hit (C i) e) (l : D.Hit (C j) e)
    (w : Later C i j) (t : i ≠ j) (a : ∀ i, D.Shore (C i)) :
    (upperSet C j).ncard < (upperSet C i).ncard := by
  refine Set.ncard_lt_ncard ?_
  constructor
  · rintro k (m|m)
    · exact .inl (w.trans m)
    have y : D.head e ∈ C k :=
      (show D.head e ∈ C j ∪ C k by rw [m];trivial).resolve_left l.2
    have d : ¬ C k ⊆ C i := fun v => h.2 (v y)
    apply or_iff_not_imp_right.mpr
    intro q
    exact ⟨by
      by_contra v
      exact b i k ⟨⟨_,h.1,(a k).1 e y⟩,q,v,d⟩,fun p => (d p).elim⟩
  intro m
  rcases m (show i ∈ upperSet C i from .inl (Later.refl C i)) with r|r
  · exact t (w.unique r)
  exact (show D.head e ∈ C j ∪ C i by rw [r];trivial).elim l.2 h.2

theorem Nested.score_distinct (b : Nested C) (h : D.Hit (C i) e) (l : D.Hit (C j) e)
    (a : ∀ i, D.Shore (C i)) (t : i ≠ j) :
    (upperSet C i).ncard ≠ (upperSet C j).ncard := by
  rcases b.compare h l with v|v
  · exact (b.score_lt h l v t a).ne'
  exact (b.score_lt l h v t.symm a).ne

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
