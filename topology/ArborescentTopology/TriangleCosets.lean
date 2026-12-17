import ArborescentTopology.BinaryGenerators

/-!
# The central exponent of the binary (2,3,5) relations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {G : Type} [Group G] {a b t q : G}

/-- Use the order-two and order-five generators downstairs, with
their central powers retained upstairs. -/
structure TrianglePair (t q : G) : Prop where
  sq : t*t = q^(-5:ℤ)
  cube : (t*q)^3 = t*t
  gen : Generates t q

theorem Binary.change (h : Binary a b) : TrianglePair (a*b) b⁻¹ := by
  constructor
  · rw [← sq,h.2.1,inv_zpow,zpow_neg,inv_inv,zpow_ofNat]
  · rw [mul_inv_cancel_right,h.1,← sq,h.2.1]
  intro H i j
  exact h.2.2 H (by simpa using H.mul_mem i j) (H.inv_mem_iff.mp j)

namespace TrianglePair

variable (h : TrianglePair t q)
include h

theorem central (x : G) : x * q^(-5:ℤ) = q^(-5:ℤ) * x := by
  let H := Subgroup.centralizer ({q^(-5:ℤ)} : Set G)
  have i : t ∈ H := by
    rw [Subgroup.mem_centralizer_singleton_iff,← h.sq,← _root_.sq]
    exact Commute.self_pow _ _
  have j : q ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.self_zpow _ _)
  exact (Subgroup.mem_centralizer_singleton_iff.mp (h.gen H i j x)).eq

theorem fifth (x : G) : x * q^5 = q^5 * x := by
  have c := h.central x
  rw [zpow_neg,zpow_ofNat] at c
  exact (Commute.inv_right_iff.mp c).eq

theorem braid : t*q*t = q⁻¹*t*q⁻¹ := by
  apply mul_right_cancel (b := q*t*q)
  calc
    _ = (t*q)^3 := by simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    _ = q^(-5:ℤ) := h.cube.trans h.sq
    _ = q⁻¹ * (t*t) * q := by rw [h.sq];group
    _ = _ := by group

theorem inverse_braid : t*q⁻¹*t = q^(-5:ℤ) * (q*t*q) := by
  calc
    _ = q*(q⁻¹*t*q⁻¹)*t := by group
    _ = q*t*q*(t*t) := by rw [← h.braid];group
    _ = _ := by rw [h.sq,h.central]

theorem back {x y : G} {n : ℤ} (e : x*t = q^n*y) : y*t = q^(-5-n)*x := by
  apply mul_left_cancel (a := q^n)
  rw [← mul_assoc,← e,mul_assoc,h.sq,h.central,← mul_assoc,← zpow_add]
  rw [show n + (-5-n) = -5 by omega]

end TrianglePair

end Jones.Arborescent.Pillow.Geometry.Holonomy
