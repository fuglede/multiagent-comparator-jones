import ArborescentTopology.DicutColor

/-!
# Bounding a family of directed cuts by packing and load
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

def Avoid (D : Digraph R E) (F : Set E) (U : Set R) :=
  D.Shore U ∧ ∀ e ∈ F, ¬ D.Hit U e

def Packing (D : Digraph R E) (F : Set E) (C : ι → Set R) : Prop :=
  (∀ i, D.Avoid F (C i)) ∧ ∀ e i j, D.Hit (C i) e → D.Hit (C j) e → i = j

def Limit (D : Digraph R E) (F : Set E) (n : ℕ) :=
  ∀ (ι : Type) [Fintype ι] (C : ι → Set R), D.Packing F C → Fintype.card ι ≤ n

theorem not_limit (h : ¬ D.Limit F n) :
    ∃ B : Fin (n+1) → Set R, D.Packing F B := by
  by_contra v
  apply h
  intro ι _ C a
  by_contra! p
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (n+1)) ≤ Fintype.card ι by rw [Fintype.card_fin];exact p)
  exact v ⟨C ∘ f,fun i => a.1 _,fun e _ _ k l => f.injective (a.2 e _ _ k l)⟩

variable [Fintype ι]

theorem usage_zero : D.usage C e = 0 ↔ ∀ i, ¬ D.Hit (C i) e := by
  rw [usage_eq,Set.ncard_eq_zero]
  exact ⟨fun h i b => Set.notMem_empty i (h ▸
    (show i ∈ {i | D.Hit (C i) e} from b)),fun h => Set.eq_empty_of_forall_notMem h⟩

theorem Packing.usage_le (a : D.Packing F C) (e : E) : D.usage C e ≤ 1 := by
  rw [usage_eq,Set.ncard_le_one]
  exact fun _ u _ v => a.2 e _ _ u v

theorem usage_pos (h : D.Hit (C i) e) : 0 < D.usage C e := by
  rw [usage_eq,Set.ncard_pos]
  exact ⟨i,h⟩

theorem Limit.capacity [Finite R] (p : D.Limit F n) (a : ∀ i, D.Avoid F (C i))
    (u : ∀ e, D.usage C e ≤ m) :
    Fintype.card ι ≤ m * n := by
  obtain ⟨B,h,v,l⟩ := uncross (C := C) (D := D) fun i => (a i).1
  have t (e) : D.usage B e ≤ m := v.symm ▸ u e
  have y (i) : D.Avoid F (B i) := by
    refine ⟨h i,fun e r => usage_zero.mp ?_ i⟩
    rw [v]
    exact usage_zero.mpr fun k => (a k).2 e r
  have b (i : ι) : 0 < m := by
    obtain ⟨e,k⟩ := (h i).hit
    exact (usage_pos k).trans_le (t e)
  obtain ⟨c,w⟩ := l.color h b t
  have j (d : Fin m) : Fintype.card {i // c i = d} ≤ n := by
    apply p _ (fun i => B i.val)
    exact ⟨fun i => y i.val,fun e i j k l =>
      Subtype.ext (w e _ _ k l (i.prop.trans j.prop.symm))⟩
  have d := Finset.sum_le_card_nsmul Finset.univ
    (fun d => Fintype.card {i // c i = d}) n (fun i _ => j i)
  have f := Fintype.sum_fiberwise c (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at f
  simpa only [f,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using d

end Digraph

end Jones.Arborescent.Pillow.Geometry.Screen
