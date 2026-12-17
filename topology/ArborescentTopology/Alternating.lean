import ArborescentTopology.TorusSubgroup

/-!
# Alternating products cannot return to the amalgamating subgroup
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Monoid PushoutI CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {H : Type} [Group H]
    {φ : ∀ i, H →* F i} {x : F false} {y : F true}

theorem reduced_cons {i} {a : F i} {w : Word F} (h : Reduced φ w)
    (u : a ∉ (φ i).range) (m : w.fstIdx ≠ some i) (n : a ≠ 1) :
    Reduced φ (Word.cons a w m n) := by
  intro g e
  change g ∈ (⟨i,a⟩ : Sigma F) :: w.toList at e
  rcases List.mem_cons.mp e with rfl|e
  · exact u
  exact h g e

theorem alternating_word (l : x ∉ (φ false).range) (r : y ∉ (φ true).range) (n : ℕ) :
    ∃ w : Word F, Reduced φ w ∧
      ofCoprodI (φ := φ) w.prod = (PushoutI.of true y * PushoutI.of false x)^n ∧
      w.fstIdx ≠ some false ∧ (0 < n → w.fstIdx = some true) := by
  induction n with
  | zero =>
    exact ⟨Word.empty,by simp [Reduced],by simp,by simp [Word.fstIdx],by simp⟩
  | succ n ih =>
    obtain ⟨w,t,e,h,_⟩ := ih
    have a : x ≠ 1 := fun v => l (v.symm ▸ (φ false).range.one_mem)
    have b : y ≠ 1 := fun v => r (v.symm ▸ (φ true).range.one_mem)
    have q : (Word.cons x w h a).fstIdx ≠ some true := by simp
    refine ⟨_,reduced_cons (reduced_cons t l h a) r q b,?_,by simp,fun _ => by simp⟩
    rw [Word.prod_cons,Word.prod_cons,map_mul,map_mul,ofCoprodI_of,ofCoprodI_of,e,
      pow_succ',mul_assoc]

theorem alternating_power (u : ∀ i, Function.Injective (φ i))
    (l : x ∉ (φ false).range) (r : y ∉ (φ true).range)
    {k : ℤ} (e : (PushoutI.of (φ := φ) true y * PushoutI.of false x)^k ∈ (base φ).range) :
    k = 0 := by
  by_contra v
  obtain ⟨w,t,p,_,h⟩ := alternating_word l r k.natAbs
  have m : ofCoprodI (φ := φ) w.prod ∈ (base φ).range := by
    rw [p,← zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 k with f|f
    · rwa [abs_of_nonneg f]
    rw [abs_of_nonpos f,zpow_neg]
    exact (base φ).range.inv_mem e
  have j := h (by omega)
  rw [t.eq_empty_of_mem_range u m] at j
  contradiction

end Jones.Arborescent.Pillow.Geometry.Holonomy
