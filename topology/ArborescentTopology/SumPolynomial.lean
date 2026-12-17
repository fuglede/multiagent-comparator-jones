import ArborescentTopology.SewnPolynomial

/-!
# Alexander polynomials for a horizontal sum with nonzero windings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Polynomial

def series (n : ℤ) := ∑ i ∈ Finset.range n.natAbs, (X : ℚ[X])^i

theorem series_eval (n : ℤ) : (series n).eval 1 = n.natAbs := by
  rw [series,eval_geom_sum]
  simp

theorem series_ne {n : ℤ} (h : n ≠ 0) : series n ≠ 0 := by
  intro e
  have t := series_eval n
  rw [e,eval_zero] at t
  exact Int.natAbs_ne_zero.mpr h (by exact_mod_cast t.symm)

theorem series_identity (n : ℤ) : series n * (X - 1) = X^n.natAbs - 1 := geom_sum_mul _ _

theorem series_cancel (a b m n : ℤ) (p l r : ℚ[X])
    (t : (X^m.natAbs - 1) * (X^n.natAbs - 1) * (l*r) =
      (X^a.natAbs - 1) * (X^b.natAbs - 1) * p) :
    series m * series n * (l*r) = series a * series b * p := by
  have e : (X : ℚ[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1:ℚ)
  apply mul_right_cancel₀ (pow_ne_zero 2 e)
  rw [← series_identity m,← series_identity n,← series_identity a,← series_identity b] at t
  simp only [pow_two]
  exact (show _ = series m * (X-1) * (series n * (X-1)) * (l*r) from by ring).trans
    (t.trans (by ring))

attribute [local instance] Branched.two_pos

variable {A B : Set Ball} {U : Piece A} {W : Piece B} {x y : V}
variable {n : ℤ}

theorem sum_polynomial (p : Profile U.cover.port x) (q : Profile W.cover.port y)
    (l : LocalExtension U.X) (r : LocalExtension W.X) (a : Primitive (x.sum y))
    {c : Cochain (attachments U.cover W.cover).Space ℤ} (h : Closed c)
    (u : Traces (outer U.cover W.cover) (x.sum y) c (-n))
    (i : n ≠ 0) (j : x.q ≠ 0) (k : y.q ≠ 0)
    [Module.Finite ℚ (H1 (Sheet c))]
    [Module.Finite ℚ (H1 (Sheet (pull c (attachments U.cover W.cover).left)))]
    [Module.Finite ℚ (H1 (Sheet (pull c (attachments U.cover W.cover).right)))] :
    series n * series (n*x.q*y.q) *
        (characteristic (h.pullback (attachments U.cover W.cover).left_continuous) *
         characteristic (h.pullback (attachments U.cover W.cover).right_continuous)) =
      series (n*y.q) * series (n*x.q) * characteristic h := by
  obtain ⟨⟨d⟩,⟨b⟩,⟨t⟩,⟨v⟩⟩ := sum_indices p q l r a h u
  have e := mul_ne_zero (mul_ne_zero i j) k
  have g := sewn_polynomial (attachments U.cover W.cover) h d b t v
    i (mul_ne_zero i k) (mul_ne_zero i j) (neg_ne_zero.mpr e)
    (one_trivial fun _ => sum_seam p q a h u e)
  rw [Int.natAbs_neg] at g
  exact series_cancel _ _ _ _ _ _ _ g

end Jones.Arborescent.Pillow.Geometry.Alexander
