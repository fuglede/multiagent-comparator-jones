import ArborescentTopology.TwistMeridian

/-!
# Half-turn parity and the choice of opposite final clasp signs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Winding

variable {F : Angle → Angle} {n : ℤ}

namespace Twists

variable {x y u : ℝ} {m : ℕ} {t : Fin m → Bool}

def even (k : ℤ) := decide (k % 2 = 0)

def sense (b : Bool) : ℤ := if b then -1 else 1

def sum (t : Fin m → Bool) : ℤ := ∑ j, sense (t j)

theorem sense_eq (b : Bool) : (sense b : ℝ) = sign (!b) := by
  cases b <;> norm_num [sense,sign]

theorem vector_add (k : ℤ) (v : ℝ) :
    let a := vector (phase v+east)
    vector (phase (k+v) + east) = (sign (even k)*a.1,sign (even k)*a.2) := by
  have t : phase (k:ℝ) = if even k then 0 else phase 1 := by
    unfold even
    split
    · have h : k = 0+2*(k/2) := by simp_all;omega
      exact phase_iff.mpr ⟨k/2,by exact_mod_cast h⟩
    have h : k = 1+2*(k/2) := by simp_all;omega
    exact phase_iff.mpr ⟨k/2,by exact_mod_cast h⟩
  have j : phase (k+v) + east = phase v+east+phase k :=
    show phase k + phase v + east = _ from by abel
  rw [j,t]
  cases even k
  · simp [vector,Comparison.rim_opposite,oppositeDisk,sign]
    rfl
  simp [sign]

theorem sum_clasp (t : Fin m → Bool) (b : Bool) : sum (m:=m+1) (Fin.snoc t b) =
    sum t + sense b := by
  rw [sum,Fin.sum_univ_castSucc]
  simp [sum]

theorem adjacent (n : ℤ) :
    ∃ (m : ℕ) (t : Fin m → Bool),
      sum (m:=m+1) (Fin.snoc t true) = 2*n ∧ sum (m:=m+1) (Fin.snoc t false) = 2*(n+1) := by
  let k := 2*n+1
  refine ⟨k.natAbs,fun _ => decide (k < 0),?_⟩
  have e : sum (fun _ : Fin k.natAbs => decide (k < 0)) = 2*n+1 := by
    change _ = k
    by_cases h : k < 0
    · simp [sum,sense,h,abs_of_neg h]
    simp [sum,sense,h,abs_of_nonneg (not_lt.mp h)]
  rw [sum_clasp,sum_clasp,e]
  norm_num [sense]
  omega

end Twists

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
