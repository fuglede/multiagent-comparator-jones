import ArborescentTopology.Dijoin

/-!
# Maximum disjoint directed cuts and a matching minimum dijoin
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

theorem Meets.limit {S : Set E} (h : D.Meets F S) : D.Limit F S.ncard := by
  intro ι _ C a
  choose v s t using fun i => h _ (a.1 i)
  let f (i) : S := ⟨v i,s i⟩
  have b : Function.Injective f := by
    intro i j m
    have q : v i = v j := congrArg Subtype.val m
    exact a.2 (v j) i j (q ▸ t i) (t j)
  simpa only [Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := ι)] using
    Nat.card_le_card_of_injective f b

theorem optimum (D : Digraph R E) (F : Set E) :
    ∃ n, D.Limit F n ∧ ∃ C : Fin n → Set R, D.Packing F C := by
  have t : D.Meets F Set.univ := by
    intro U k
    obtain ⟨e,h⟩ := k.1.hit
    exact ⟨e,Set.mem_univ _,h⟩
  have w : ∃ n, D.Limit F n := ⟨_,t.limit⟩
  refine ⟨Nat.find w,Nat.find_spec w,?_⟩
  cases h : Nat.find w with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ n => exact not_limit (Nat.find_min w (by omega))

variable [Finite R]

theorem lucchesi_younger (D : Digraph R E) (F : Set E) :
    ∃ (n : ℕ) (S : Set E) (C : Fin n → Set R), S.ncard = n ∧ D.Meets F S ∧
      D.Packing F C ∧ Nested C := by
  obtain ⟨n,k,C,a⟩ := D.optimum F
  obtain ⟨S,h,t⟩ := k.meets
  have b := t.limit _ C a
  rw [Fintype.card_fin] at b
  obtain ⟨B,u,v,l⟩ := uncross (D := D) (C := C) fun i => (a.1 i).1
  refine ⟨n,S,B,h.antisymm b,t,⟨fun i => ⟨u i,?_⟩,?_⟩,l⟩
  · intro e m
    exact usage_zero.mp (show D.usage B e = 0 by
      rw [v];exact usage_zero.mpr fun j => (a.1 j).2 _ m) i
  intro e i j x y
  have w : D.usage B e ≤ 1 := by rw [v];exact a.usage_le e
  rw [usage_eq,Set.ncard_le_one] at w
  exact w i x j y

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
