import ArborescentTopology.TwistedBoundary

/-!
# The cokernel gives consistent signs at all crossings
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

def point {α : Type} [DecidableEq α] (x : α) : α → ℚ := Pi.single x 1

theorem outgoing_single (v : Visit n) (i : Fin n) :
    (point v) (i,false) + (point v) (i,true) =
    point v.1 i := by
  rcases v with ⟨j,_|_⟩ <;> simp [point,Pi.single_apply]

theorem incoming_single (v : Visit n) (i : Fin n) :
    B.incoming (point v) (i,false) + B.incoming (point v) (i,true) =
      adjust (B.twist v) (point (π v).1 i) := by
  have t (w : Visit n) :
      B.incoming (point v) w = adjust (B.twist v) (point (π v) w) := by
    by_cases h : w = π v
    · simp [incoming,point,h]
    have u : π.symm w ≠ v := fun q => h (π.symm_apply_eq.mp q)
    simp [incoming,adjust,point,h,u]
  rw [t,t,← outgoing_single]
  cases B.twist v <;> simp [adjust,add_comm]

abbrev Residue := (Fin n → ℚ) ⧸ LinearMap.range B.boundary

def residue (i : Fin n) : B.Residue :=
  (LinearMap.range B.boundary).mkQ (point i)

theorem step (v : Visit n) :
    B.residue v.1 = adjust (B.twist v) (B.residue (π v).1) := by
  have t : B.boundary (point v) =
      point v.1 - adjust (B.twist v) (point (π v).1) := by
    ext i
    change point v (i,false) + point v (i,true) -
      (B.incoming _ _ + B.incoming _ _) = _
    rw [outgoing_single,B.incoming_single,Pi.sub_apply]
    cases B.twist v <;> rfl
  have h := (Submodule.Quotient.eq (LinearMap.range B.boundary)).mpr
    (show point v.1 - adjust (B.twist v) (point (π v).1) ∈
      LinearMap.range B.boundary from ⟨_,t⟩)
  change B.residue _ = (LinearMap.range B.boundary).mkQ _ at h
  cases k : B.twist v <;> simp only [k,adjust,Bool.false_eq_true,ite_false,ite_true,map_neg] at h ⊢
  all_goals exact h

theorem same_sign (i j : Fin n) :
    B.residue j = B.residue i ∨ B.residue j = -B.residue i := by
  let S := {v : Visit n | B.residue v.1 = B.residue i ∨ B.residue v.1 = -B.residue i}
  have k : S = Set.univ := by
    apply B.circuit S ⟨(i,false),.inl rfl⟩
    intro v h
    have d := B.step v
    change _ = _ ∨ _ = _ at h ⊢
    cases t : B.twist v <;> simp [t,adjust] at d <;> grind
  exact show (j,false) ∈ S by rw [k];trivial

theorem positive_residue : 0 < finrank ℚ B.Residue := by
  have l := B.boundary.finrank_range_add_finrank_ker
  have a := (LinearMap.range B.boundary).finrank_quotient_add_finrank
  rw [finrank_pi,Fintype.card_fin] at a
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at l
  have d := B.lower
  unfold Residue
  omega

end PlanarData

end Jones.Arborescent.Pillow.Geometry.Screen
