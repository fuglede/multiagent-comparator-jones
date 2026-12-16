import ArborescentTopology.Pairing
import ArborescentTopology.Intervals
import Proofs.ConwayCoefficients

/-!
# Unknot detection for the closure of two rational inputs

The conclusion is an ambient isotopy in the round three-sphere to its
standard great circle. The determinant test uses the same reflected
numerator pairing as the two-state calculation. Neither a rational
tangle classification theorem nor a recognition axiom is assumed.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Raw Raw.Laurent

theorem unit_link {a b : V} (h : V.UnitVal (a.pair b)) :
    Ambient (link (Ball.slope a) (Ball.slope b.dual)) reference := by
  let g : M := ⟨a.q, -b.q * a.pair b, a.p, b.p * a.pair b⟩
  have det : g.det = 1 := by
    have e : a.pair b * a.pair b = 1 := by rcases h with t | t <;> rw [t] <;> decide
    simp only [g, M.det, V.pair] at e ⊢
    grind
  have u : g.act ⟨1, 0⟩ = a := by simp [g, M.act]
  have v : V.Projective (g.act ⟨0, 1⟩) b.dual := by
    rcases h with e | e
    · right; simp [g, M.act, V.sign, V.dual, e]
    · left; simp [g, M.act, V.dual, e]
  have k := link_linear ⟨1, 0⟩ ⟨0, 1⟩ g det
  rw [u, Ball.slope_sign v] at k
  exact k.symm

def closure (x y : Expr) (hx : x.box) (hy : y.box) : Set RoundThree :=
  round '' numerator (Ball.rational x hx) (Ball.rational y hy)

def Unknotted (K : Set RoundThree) : Prop := Ambient K (Equator (m := euclidean))

theorem unit_closure {x y : Expr} (hx : x.box) (hy : y.box)
    (h : V.UnitVal (x.vec.pair y.vec)) : Unknotted (closure x y hx hy) := by
  have e := numerator_relative (Ball.rational_slope x hx) (Ball.rational_slope y hy)
  unfold numerator at e
  rw [Ball.reflected_slope] at e
  exact ((e.trans (unit_link h)).transport round).trans round_reference

theorem rational_determinant {x y : Expr} (hx : x.box) (hy : y.box)
    {w : ℤ} {v : Poly} (r : Represents x y w v) (u : V.UnitVal (value v)) :
    Ball.TwoArcs (Ball.rational x hx) ∧ Ball.TwoArcs (Ball.rational y hy) ∧
    Unknotted (closure x y hx hy) :=
  ⟨Ball.rational_arcs x hx, Ball.rational_arcs y hy,
    unit_closure hx hy ((x.atVec.unit y.atVec).mp (r.det u))⟩

theorem rational_jones_one {x y : Expr} (hx : x.box) (hy : y.box) (w : ℤ)
    (h : ∀ n : ℤ, coeff (jones x y w) n = if n = 0 then 1 else 0) :
    Unknotted (closure x y hx hy) := by
  have r : Represents x y w [(1, 0)] := by
    intro n
    rw [h]
    simp [coeff, substitute, weight, eq_comm]
  exact (rational_determinant hx hy r (by unfold V.UnitVal; decide)).2.2

end Jones.Arborescent.Pillow.Geometry.Three
