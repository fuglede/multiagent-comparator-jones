import ArborescentTopology.SeriesJet

/-!
# Normalization and parity of the Alexander polynomial of a sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

structure Normalized (p : ℚ[X]) (j : ℚ) : Prop extends Centred p j where
  at_one : p.eval 1 = 1
  even : Even p.natDegree

theorem Normalized.one : Normalized 1 0 :=
  ⟨Centred.one,eval_one,by simp⟩

variable {a b n : ℤ}

theorem even_cross (h : ∃ i j : ℤ, i*a+j*b = 1) (n : ℤ) :
    n.natAbs % 2 + (n*a*b).natAbs % 2 = (n*b).natAbs % 2 + (n*a).natAbs % 2 := by
  obtain ⟨i,j,e⟩ := h
  have t : a.natAbs%2 = 1 ∨ b.natAbs%2 = 1 := by
    rw [← Nat.two_dvd_ne_zero,← Nat.two_dvd_ne_zero]
    by_contra! w
    have d : 2 ∣ a := Int.natAbs_dvd_natAbs.mp w.1
    have k : 2 ∣ b := Int.natAbs_dvd_natAbs.mp w.2
    have m := dvd_add (dvd_mul_of_dvd_right d i) (dvd_mul_of_dvd_right k j)
    rw [e] at m
    omega
  simp only [Int.natAbs_mul]
  rcases t with t|t
  · rw [Nat.mul_mod (n.natAbs*a.natAbs),Nat.mul_mod n.natAbs a.natAbs,t,mul_one,
      Nat.mod_mod,← Nat.mul_mod,add_comm]
  rw [Nat.mul_mod (n.natAbs*a.natAbs),Nat.mul_mod n.natAbs b.natAbs,t,mul_one,mul_one,
    Nat.mod_mod,Nat.mod_mod]

variable {p l r : ℚ[X]} {u v : ℚ}

theorem sum_value (i : n ≠ 0) (j : a ≠ 0) (k : b ≠ 0)
    (w : Normalized l u) (z : Normalized r v)
    (g : series n * series (n*a*b) * (l*r) = series (n*b) * series (n*a) * p) :
    p.eval 1 = 1 := by
  have e := congrArg (eval (1:ℚ)) g
  simp only [eval_mul,series_eval,w.at_one,z.at_one,mul_one] at e
  have t : (n.natAbs:ℚ) * (n*a*b).natAbs = ((n*b).natAbs:ℚ) * (n*a).natAbs := by
    simp only [Int.natAbs_mul,Nat.cast_mul]
    ring
  have q {x : ℤ} (h : x ≠ 0) : (x.natAbs:ℚ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr h
  apply mul_left_cancel₀ (mul_ne_zero (q (mul_ne_zero i k)) (q (mul_ne_zero i j)))
  exact e.symm.trans (t.trans (mul_one _).symm)

theorem sum_parity (i : n ≠ 0) (j : a ≠ 0) (k : b ≠ 0)
    (h : ∃ s t : ℤ, s*a+t*b = 1) (w : Normalized l u) (z : Normalized r v)
    (g : series n * series (n*a*b) * (l*r) = series (n*b) * series (n*a) * p) :
    Even p.natDegree := by
  have d := congrArg natDegree g
  have m := series_ne i
  have s := series_ne (mul_ne_zero i j)
  have t := series_ne (mul_ne_zero i k)
  have o := series_ne (mul_ne_zero (mul_ne_zero i j) k)
  have e : p ≠ 0 := by
    intro e
    have q := sum_value i j k w z g
    simp [e] at q
  rw [natDegree_mul (mul_ne_zero m o) (mul_ne_zero w.ne z.ne),
    natDegree_mul (mul_ne_zero t s) e,natDegree_mul m o,natDegree_mul w.ne z.ne,
    natDegree_mul t s] at d
  rw [Nat.even_iff]
  have := even_cross h n
  have := series_degree i
  have := series_degree (mul_ne_zero i j)
  have := series_degree (mul_ne_zero i k)
  have := series_degree (mul_ne_zero (mul_ne_zero i j) k)
  have := Nat.even_iff.mp w.even
  have := Nat.even_iff.mp z.even
  omega

theorem normalized_sum (i : n ≠ 0) (j : a ≠ 0) (k : b ≠ 0)
    (h : ∃ s t : ℤ, s*a+t*b = 1) (w : Normalized l u) (z : Normalized r v)
    (g : series n * series (n*a*b) * (l*r) = series (n*b) * series (n*a) * p) :
    Normalized p (u + v + (n:ℚ)^2 * ((a:ℚ)^2-1) * ((b:ℚ)^2-1)) := by
  refine ⟨?_,sum_value i j k w z g,sum_parity i j k h w z g⟩
  have x := series_jet (mul_ne_zero i j)
  have y := series_jet (mul_ne_zero i k)
  have e := (series_jet i).mul (series_jet (mul_ne_zero (mul_ne_zero i j) k))
  apply (y.mul x).cancel
  rw [← g]
  convert e.mul (w.toCentred.mul z.toCentred) using 1
  push_cast
  ring

end Jones.Arborescent.Pillow.Geometry.Alexander
