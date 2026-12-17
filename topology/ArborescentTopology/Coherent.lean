import ArborescentTopology.CrossingSigns

/-!
# Orientability and exactness of the face difference sequence
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

namespace PlanarData

variable (B : PlanarData π R)

theorem span_residue (i : Fin n) (x : B.Residue) : ∃ t : ℚ, t • B.residue i = x := by
  obtain ⟨y,rfl⟩ := (LinearMap.range B.boundary).mkQ_surjective x
  apply Submodule.mem_span_singleton.mp
  have t : ∑ j, y j • point j = y := by
    conv => rhs;rw [← Finset.univ_sum_single y]
    apply Finset.sum_congr rfl
    intro j _
    simp [point,← Pi.single_smul]
  rw [← t,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  change B.residue j ∈ _
  rcases B.same_sign i j with u|u
  · rw [u];exact Submodule.mem_span_singleton_self _
  rw [u];exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

theorem residue_nonzero (i : Fin n) : B.residue i ≠ 0 := by
  have := nontrivial_of_finrank_pos B.positive_residue
  obtain ⟨x,h⟩ := exists_ne (0 : B.Residue)
  obtain ⟨t,rfl⟩ := B.span_residue i x
  exact fun v => h (by rw [v,smul_zero])

theorem exact (i : Fin n) : LinearMap.range B.gradient = LinearMap.ker B.boundary := by
  have a : finrank ℚ B.Residue ≤ 1 := by
    have d := LinearMap.finrank_le_finrank_of_surjective
      (show Function.Surjective (LinearMap.toSpanSingleton ℚ B.Residue (B.residue i)) from
        B.span_residue i)
    rwa [finrank_self] at d
  refine Submodule.eq_of_le_of_finrank_le B.exact_le ?_
  have l := B.boundary.finrank_range_add_finrank_ker
  have v := (LinearMap.range B.boundary).finrank_quotient_add_finrank
  rw [finrank_pi,Fintype.card_fin] at v
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at l
  have t := B.gradient_rank
  unfold Residue at a
  omega

def Coherent (c : Fin n → Bool) : Prop :=
  ∀ v, c v.1 = (B.twist v ^^ c (π v).1)

theorem coherent (z : 0 < n) : ∃ c, B.Coherent c := by
  let i : Fin n := ⟨0,z⟩
  have u : B.residue i ≠ -B.residue i := by
    intro b
    have d : (2:ℚ) • B.residue i = 0 := by
      rw [two_smul,← eq_neg_iff_add_eq_zero]
      exact b
    exact B.residue_nonzero i ((smul_eq_zero.mp d).resolve_left (by norm_num))
  let c (j : Fin n) := decide (B.residue j ≠ B.residue i)
  have w (j) : B.residue j = adjust (c j) (B.residue i) := by
    rcases B.same_sign i j with h|h
    · simp [c,h,adjust]
    have d : B.residue j ≠ B.residue i :=
      fun v => u (v.symm.trans h)
    simpa only [c,decide_eq_true d,adjust,ite_true] using h
  refine ⟨c,fun v => ?_⟩
  have d := B.step v
  rw [w v.1,w (π v).1] at d
  cases h : c v.1 <;> cases l : c (π v).1 <;> cases t : B.twist v <;>
    simp [h,l,t,adjust] at d ⊢ <;> first | exact u d | exact u d.symm

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
