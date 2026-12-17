import ArborescentTopology.TriangleRows

/-!
# The multiplication table on twelve cyclic cosets
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

namespace TrianglePair

variable {G : Type} [Group G] {t q : G}

def rep (t q : G) : Fin 12 → G :=
  ![1,upper t q (-2),upper t q (-1),upper t q 0,upper t q 1,upper t q 2,
    lower t q (-2),lower t q (-1),lower t q 0,lower t q 1,lower t q 2,last t q]

variable (h : TrianglePair t q)
include h

theorem step_t (i : Fin 12) : ∃ (j : Fin 12) (n : ℤ), rep t q i*t = q^n * rep t q j := by
  have a : rep t q 0*t = q^(0:ℤ) * rep t q 3 := by
    change 1*t = q^(0:ℤ)*upper t q 0
    simp [upper]
  have b : rep t q 5*t = q^(0:ℤ) * rep t q 8 := by
    change upper t q 2*t = q^(0:ℤ)*lower t q 0
    simp [lower]
  have c : rep t q 6*t = q^(0:ℤ) * rep t q 11 := by
    rw [zpow_zero,one_mul]
    rfl
  fin_cases i
  · exact ⟨3,_,a⟩
  · exact ⟨9,_,h.upper_neg_two⟩
  · exact ⟨4,_,h.back h.upper_one⟩
  · exact ⟨0,_,h.back a⟩
  · exact ⟨2,_,h.upper_one⟩
  · exact ⟨8,_,b⟩
  · exact ⟨11,_,c⟩
  · exact ⟨10,_,h.lower_neg_one⟩
  · exact ⟨5,_,h.back b⟩
  · exact ⟨1,_,h.lower_one⟩
  · exact ⟨7,_,h.back h.lower_neg_one⟩
  exact ⟨6,_,h.back c⟩

omit h in
theorem advance (x q : G) (n : ℤ) :
    x*q^n*q = q^(0:ℤ)*(x*q^(n+1)) := by rw [zpow_zero,one_mul,zpow_add,zpow_one,mul_assoc]

theorem wrap (x : G) : x*q^(2:ℤ)*q = q^(5:ℤ)*(x*q^(-2:ℤ)) := by
  rw [zpow_ofNat,zpow_ofNat,mul_assoc,← pow_succ]
  exact h.wrap_five x

theorem step_q (i : Fin 12) : ∃ (j : Fin 12) (n : ℤ), rep t q i*q = q^n * rep t q j := by
  fin_cases i
  · exact ⟨0,1,by change 1*q = q^(1:ℤ)*1; simp⟩
  · exact ⟨2,0,advance t q (-2)⟩
  · exact ⟨3,0,advance t q (-1)⟩
  · exact ⟨4,0,advance t q 0⟩
  · exact ⟨5,0,advance t q 1⟩
  · exact ⟨1,5,h.wrap t⟩
  · exact ⟨7,0,advance (upper t q 2*t) q (-2)⟩
  · exact ⟨8,0,advance (upper t q 2*t) q (-1)⟩
  · exact ⟨9,0,advance (upper t q 2*t) q 0⟩
  · exact ⟨10,0,advance (upper t q 2*t) q 1⟩
  · exact ⟨6,5,h.wrap (upper t q 2*t)⟩
  exact ⟨11,-1,by rw [zpow_neg_one];exact h.last_inverse⟩

end TrianglePair

end Jones.Arborescent.Pillow.Geometry.Holonomy
