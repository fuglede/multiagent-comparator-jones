import ArborescentTopology.ExitRead

/-!
# Recovering points on a single open face of the projection sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {F G : Angle → Plane} {l : Pairs → ℝ}

variable {H : Angle → Plane} {m n : ℤ}

open Flatten

theorem decode_cont (p : Plane) : Continuous (decode p) := by
  unfold decode axial
  fun_prop

theorem decode_pos (p x : Plane) : 0 < gauge (decode p x) := by
  apply (gauge_nonneg _).lt_of_ne
  intro t
  have b := gauge_zero t.symm
  have v : axial x = 0 := congrArg Prod.snd b
  have w : x = 0 := by simpa [decode,v] using congrArg Prod.fst b
  norm_num [w,axial] at v

theorem read_cont (p : Plane) : Continuous (read p) :=
  divide_cont (decode_cont p).fst
    ((show Continuous gauge by unfold gauge;fun_prop).comp (decode_cont p)) (decode_pos p)

theorem read_inj (p : Plane) (q : 0 < axial x * axial y) (l : read p x = read p y) :
    x = y := by
  obtain ⟨r,k,d,b⟩ := divide_eq (decode_pos p x) (decode_pos p y) l
  have t : |axial y| = r * |axial x| := by
    change LocalCrossing.weight (decode p y).1 + |axial y| =
      r * (LocalCrossing.weight (decode p x).1 + |axial x|) at b
    rw [d,weight_scale k,mul_add] at b
    exact add_left_cancel b
  have g : axial y = r * axial x := by
    rcases (mul_pos_iff.mp q) with ⟨a,c⟩|⟨a,c⟩
    · rwa [abs_of_pos a,abs_of_pos c] at t
    rw [abs_of_neg a,abs_of_neg c] at t
    linarith
  have f : y = r • x := by
    have d₁ := congrArg Prod.fst d
    have d₂ := congrArg Prod.snd d
    simp only [decode,g,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at d₁ d₂
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
  have h : (r-1)*(1+r*square x) = 0 := by
    rw [f] at g
    simp only [axial,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at g
    unfold square
    linarith
  have b : 0 ≤ square x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  rw [f,e,one_smul]

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
