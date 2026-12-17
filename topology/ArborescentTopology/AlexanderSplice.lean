import ArborescentTopology.AlexanderIndex

/-!
# Jones splice correction from the Alexander modules of diagram exteriors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Diagram Three Raw Raw.Laurent EvenFillings Jones.TL₂.SecondOrder

variable {d e : Diagram} {a b : Expr}

theorem splice (p : Primitive d.raw.vec) (q : Primitive e.raw.vec)
    (h : Det d.raw.col e.raw.col) (u : Substitute d a) (v : Substitute e b) :
    (defect d e a b : ℝ) = 288 * a2 d p * a2 e q := by
  obtain ⟨M⟩ := normalization p
  obtain ⟨N⟩ := normalization q
  have t := congrArg (fun z : ℚ => (z:ℝ)) (defect_formula h u v M N)
  push_cast at t
  rw [two_fillings p M,two_fillings q N] at t
  linarith

theorem diagram_splice {K : Set RoundThree} (P : Presentation K)
    (k : IsConnected K) (j : V.UnitVal (value P.coefficients)) :
    Spliced (Branched.closure P) (Piece.diagram P.left).cover (Piece.diagram P.right).cover ∧
    ∃ (a b : Expr) (p : Primitive P.left.raw.vec) (q : Primitive P.right.raw.vec),
      Substitute P.left a ∧ Substitute P.right b ∧
      IsCircle (P.left.close (draw b)) ∧ IsCircle (P.right.close (draw a)) ∧
      V.UnitVal (value (P.left.polynomial (draw b))) ∧
      V.UnitVal (value (P.right.polynomial (draw a))) ∧
      ((curvature P.coefficients - curvature (P.left.polynomial (draw b)) -
        curvature (P.right.polynomial (draw a)) : ℤ) : ℝ) =
        288 * a2 P.left p * a2 P.right q := by
  have h := (oriented_represents _ _ (P.single k)).det j
  obtain ⟨a,b,u,v⟩ := substitutes h
  obtain ⟨l,r⟩ := unit_columns P k j
  exact ⟨cover_splice P k j,a,b,l,r,u,v,(v.knot h).1,(u.knot h.symm).1,
    (v.knot h).2.1,(u.knot h.symm).2.1,splice l r h u v⟩

/-- Rational input for the wheel pairing, extracted from the symmetric derivative. -/
def coefficient (d : Diagram) (p : Primitive d.raw.vec) : ℚ := (integral p).choose

theorem coefficient_real (p : Primitive d.raw.vec) : (coefficient d p : ℝ) = a2 d p := by
  rw [(integral p).choose_spec,coefficient]
  push_cast
  rfl

theorem coefficient_index (p : Primitive d.raw.vec) :
    amount d = 24 * coefficient d p := by
  have t := index p
  rw [← coefficient_real p] at t
  exact_mod_cast t

theorem tensor_splice (p : Primitive d.raw.vec) (q : Primitive e.raw.vec)
    (h : Det d.raw.col e.raw.col) (u : Substitute d a) (v : Substitute e b) (L R : ℚ) :
    (curvature (d.polynomial e) : ℚ) -
      288 * LMO.Tensor.spliceL L R (coefficient d p) (coefficient e q) =
      (curvature (d.polynomial (draw b)) - 288 * L) +
      (curvature (e.polynomial (draw a)) - 288 * R) := by
  have t := splice p q h u v
  rw [← coefficient_real p,← coefficient_real q] at t
  have g : (defect d e a b : ℚ) = 288 * coefficient d p * coefficient e q := by
    exact_mod_cast t
  unfold defect at g
  push_cast at g
  rw [(LMO.Tensor.splice _ _ _ _).1]
  linarith

end Jones.Arborescent.Pillow.Geometry.Alexander
