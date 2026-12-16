import ArborescentTopology.SplitAt
import ArborescentTopology.ArcStraight
import Proofs.ConwayExact

/-!
# Unknot detection by the normalized expression bracket at arbitrary depth

The two inputs can have any number of sums. A placement keeps the
integral translation at each node, including at the output of a sum.
The ambient isotopy is in the round three-sphere and ends at its
equatorial great circle.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Raw Raw.Moves Ball SumBall

open Laurent

theorem AllClosures.split {x y : Expr}
    (a : AllClosures join x Vt) (b : AllClosures join y Vt) :
    AllClosures join (.sum x y) Vt := by
  apply AllClosures.of_sum
  intro A B C h k m
  rw [(vertical_placed C).mp m]
  obtain ⟨s, t⟩ := cut_at_vertical b k
  exact ((replace_arc A B (straight_arc s t)).transport round).trans
    (a _ _ h ((vertical_placed _).mpr rfl))

theorem circle_sound {x y : Expr} (d : Circle x y) : AllClosures join x y := by
  induction d with
  | round => exact all_rational _ trivial trivial (by unfold V.UnitVal; decide)
  | cap m _ i => exact i.cap m
  | root r _ i => exact i.root r
  | neutral _ i => exact i.neutral
  | slide b _ i => exact i.slide b
  | split _ _ i j => exact i.split j

theorem below_48 {x y : Expr} {w : ℤ} {v : Poly} (h : Represents x y w v)
    (u : V.UnitVal (value v)) (c : curvature v < 48) :
    AllClosures join x y :=
  circle_sound (Moves.below h u c)

/-- No framing or choice of writhe is required for this implication. -/
theorem signed_monomial {x y : Expr} (h : Monomial (closed x y)) :
    AllClosures join x y :=
  circle_sound ((exact_result x y).1.mpr h)

theorem nontrivial_gap {x y : Expr} {w : ℤ} {v : Poly} (h : Represents x y w v)
    (u : V.UnitVal (value v)) {A B : Set Ball} (a : Placed join x A)
    (b : Placed join y B) (k : ¬ Unknotted (round '' numerator A B)) :
    48 ≤ curvature v :=
  le_of_not_gt (fun c => k (below_48 h u c A B a b))

theorem arborescent_jones_one (x y : Expr) (w : ℤ)
    (h : ∀ n : ℤ, coeff (jones x y w) n = if n = 0 then 1 else 0)
    {A B : Set Ball} (a : Placed join x A) (b : Placed join y B) :
    Ambient (round '' numerator A B) (Equator (m := euclidean)) :=
  circle_sound (Moves.jones_one x y w h) A B a b

theorem realized_jones_one (x y : Expr) (w : ℤ)
    (h : ∀ n : ℤ, coeff (jones x y w) n = if n = 0 then 1 else 0) :
    ∃ A B, Placed join x A ∧ Placed join y B ∧
      Ambient (round '' numerator A B) (Equator (m := euclidean)) := by
  obtain ⟨A, a⟩ := Placed.exists_input join x
  obtain ⟨B, b⟩ := Placed.exists_input join y
  exact ⟨A, B, a, b, arborescent_jones_one x y w h a b⟩

end Jones.Arborescent.Pillow.Geometry.Three
