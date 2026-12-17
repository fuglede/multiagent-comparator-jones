import ArborescentTopology.TriangleOrder
import ArborescentTopology.SpecialLinearImports

/-!
# An explicit generating pair in the binary icosahedral group SL(2,5)
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

namespace Five

open Matrix
open scoped MatrixGroups

abbrev Group5 := SL(2,ZMod 5)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem order : Nat.card Group5 = 120 := by
  rw [Matrix.card_SL_field (𝔽 := ZMod 5) 2,ZMod.card,Fin.prod_univ_two]
  decide

def a : Group5 := .mk !![0,1;-1,1] (by simp [det_fin_two_of])
def b : Group5 := .mk !![-1,-1;0,-1] (by simp [det_fin_two_of])

theorem relations : a^3 = b^5 ∧ (a*b)^2 = b^5 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ,a,b,Matrix.mul_apply,Fin.sum_univ_two] <;> decide

theorem upper :
    (SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one 1 : Group5) = b^6 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ,b,Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.transvection_coe]
  decide

theorem lower :
    (SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero 1 : Group5) * (a*b) *
      SpecialLinearGroup.transvection zero_ne_one 1 = a*b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a,b,Matrix.mul_apply,Fin.sum_univ_two,SpecialLinearGroup.transvection_coe]

theorem elementary (H : Subgroup Group5) (i j : Fin 2) (e : i ≠ j)
    (h : SpecialLinearGroup.transvection e 1 ∈ H) (c : ZMod 5) :
    SpecialLinearGroup.transvection e c ∈ H := by
  have t (n : ℕ) : SpecialLinearGroup.transvection e (n : ZMod 5) ∈ H := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,show (SpecialLinearGroup.transvection e 0 : Group5) = 1 by
        ext; simp]
      exact H.one_mem
    | succ n ih =>
      rw [Nat.cast_succ,← show SpecialLinearGroup.transvection e (n : ZMod 5) *
          SpecialLinearGroup.transvection e 1 = SpecialLinearGroup.transvection e (n+1 : ZMod 5)
          from Subtype.ext (Matrix.transvection_mul_transvection_same i j e _ _)]
      exact H.mul_mem ih h
  exact ZMod.natCast_zmod_val c ▸ t c.val

theorem binary : Binary a b := by
  refine ⟨relations.1,relations.2,?_⟩
  intro H x y g
  have u : SpecialLinearGroup.transvection (i := (0 : Fin 2)) zero_ne_one 1 ∈ H :=
    by rw [upper]; exact H.pow_mem y 6
  have v : SpecialLinearGroup.transvection (i := (1 : Fin 2)) one_ne_zero 1 ∈ H := by
    have d := H.mul_mem x y
    rw [← H.mul_mem_cancel_right d,← H.mul_mem_cancel_right u,lower]
    exact d
  refine SL2.transvection_induction (F := ZMod 5) (fun z => z ∈ H) ?_ (fun _ _ => H.mul_mem) g
  intro i j e c
  refine elementary H i j e ?_ c
  fin_cases i <;> fin_cases j
  · exact (e rfl).elim
  · exact u
  · exact v
  exact (e rfl).elim

end Five

end Jones.Arborescent.Pillow.Geometry.Holonomy
