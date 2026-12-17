import ArborescentTopology.PackDicuts

/-!
# The Lucchesi–Younger bound for hitting every directed cut
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical

namespace Digraph

variable {R E ι : Type} {D : Digraph R E} {C : ι → Set R} {U V : Set R}
variable {e : E} {i j : ι}

variable {F : Set E} {m n : ℕ}

variable [Fintype E]

/-- If every arc is omitted by some packing of size `n+1`, then the
combined family has strictly smaller maximum load than the number of arcs. -/
theorem combine (C : E → Fin (n+1) → Set R)
    (a : ∀ e, D.Packing (Insert.insert e F) (C e)) (e : E) :
    D.usage (Function.uncurry C) e ≤ (Fintype.card E).pred := by
  have b : D.usage (C e) e = 0 := usage_zero.mpr fun i => ((a e).1 i).2 e (Set.mem_insert _ _)
  have v := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun i => D.usage (C i) e) (g := fun _ => 1)
    (fun i _ => (a i).usage_le e) ⟨e,Finset.mem_univ e,by omega⟩
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at v
  apply Nat.le_pred_of_lt
  rw [usage,Fintype.sum_prod_type]
  exact v

variable [Finite R]

theorem Limit.drop [Nonempty E] (p : D.Limit F (n+1)) :
    ∃ e, D.Limit (Insert.insert e F) n := by
  by_contra! h
  choose C a using fun e => not_limit (h e)
  have u (i : E × Fin (n+1)) : D.Avoid F (Function.uncurry C i) :=
    ⟨((a i.1).1 _).1,fun e v => ((a i.1).1 _).2 e (Set.mem_insert_of_mem _ v)⟩
  have v := p.capacity u (combine C a)
  rw [Fintype.card_prod,Fintype.card_fin] at v
  have := Fintype.card_pos (α := E)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.pred_lt this.ne') (Nat.succ_pos n)).not_ge v

def Meets (D : Digraph R E) (F S : Set E) :=
  ∀ U, D.Avoid F U → ∃ e ∈ S, D.Hit U e

theorem Limit.meets (p : D.Limit F n) :
    ∃ S : Set E, S.ncard ≤ n ∧ D.Meets F S := by
  induction n generalizing F with
  | zero =>
    refine ⟨∅,by simp,fun U h => ?_⟩
    have d := p Unit (fun _ => U) ⟨fun _ => h,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    simp at d
  | succ n ih =>
    by_cases b : Nonempty E
    · obtain ⟨e,k⟩ := p.drop
      obtain ⟨S,u,f⟩ := ih k
      refine ⟨Insert.insert e S,(Set.ncard_insert_le e S).trans (Nat.succ_le_succ u),?_⟩
      intro U r
      by_cases m : D.Hit U e
      · exact ⟨_,Set.mem_insert _ _,m⟩
      have q : D.Avoid (Insert.insert e F) U := by
        refine ⟨r.1,?_⟩
        rintro i (rfl|l)
        · exact m
        exact r.2 i l
      obtain ⟨i,t,g⟩ := f U q
      exact ⟨_,Set.mem_insert_of_mem _ t,g⟩
    refine ⟨∅,by simp,fun _ r => ?_⟩
    obtain ⟨e,_⟩ := r.1.hit
    exact (b ⟨e⟩).elim

theorem dijoin (p : D.Limit ∅ n) :
    ∃ S : Set E, S.ncard ≤ n ∧ ∀ U, D.Shore U → ∃ e ∈ S, D.Hit U e := by
  obtain ⟨S,k,v⟩ := p.meets
  exact ⟨S,k,fun U d => v U ⟨d,fun _ h => h.elim⟩⟩

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
