import ArborescentTopology.Series

/-!
# Embedded knots realizing the common moments, different polynomials and span
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open Raw.Examples

namespace Series

def left (n p : ℕ) := draw (FamilyPoly.input n p)
def right := draw partner

def knot (n p : ℕ) := (left n p).close right

def poly (n p : ℕ) := polynomial (left n p) right

theorem poly_coeff (n p : ℕ) (k : ℤ) :
    coeff (poly n p) k = coeff (FamilyPoly.listT n p) k :=
  coefficients (FamilyPoly.lastHand p) (FamilyPoly.hands n p) k

theorem moments (n p : ℕ) (a : 0 < n) (b : p ≤ n) :
    value (poly n p) = 1 ∧ firstMoment (poly n p) = 0 ∧
    secondMoment (poly n p) = -288*(n:ℤ) ∧ curvature (poly n p) = 288*(n:ℤ) := by
  obtain ⟨x,y,z⟩ := FamilyPoly.jet_all (FamilyPoly.lastHand p) (FamilyPoly.hands n p)
  have eq := ext_weight (poly_coeff n p)
  have u : value (poly n p) = 1 := (eq _).trans x
  have v : firstMoment (poly n p) = 0 := (eq _).trans y
  have w : secondMoment (poly n p) = -288*(n:ℤ) := by
    refine (eq _).trans (z.trans ?_)
    have := FamilyPoly.count a b
    omega
  rw [curvature, u, v, w]
  simp

theorem balls (n p : ℕ) (a : 0 < n) (b : p ≤ n) :
    (left n p).count + right.count = 11*(n+1) := by
  have t := (good (FamilyPoly.lastHand p) (FamilyPoly.hands n p)).length
  have u := end_data.2.2.2.2.2
  have m := FamilyPoly.count a b
  rw [left, right, draw_count, draw_count, FamilyPoly.input]
  omega

theorem different {n p q : ℕ} (a : p ≤ n) (b : q ≤ n)
    (h : ∀ k, coeff (poly n p) k = coeff (poly n q) k) : p = q :=
  FamilyPoly.different a b fun k => (poly_coeff n p k).symm.trans ((h k).trans (poly_coeff n q k))

theorem span (n : ℕ) (h : 0 < n) : FamilyPoly.Span (poly n n) (7*(n:ℤ)+6) := by
  obtain ⟨l,r,c,a,b,v⟩ := FamilyPoly.span n h
  exact ⟨l,r,c, by rwa [poly_coeff], by rwa [poly_coeff],
    fun k e => v k (by rwa [← poly_coeff])⟩

theorem family (n : ℕ) (h : 0 < n) :
    (∀ p : Fin (n+1), IsCircle (knot n p) ∧
      (left n p).count + right.count = 11*(n+1) ∧
      value (poly n p) = 1 ∧ firstMoment (poly n p) = 0 ∧
      secondMoment (poly n p) = -288*(n:ℤ) ∧ curvature (poly n p) = 288*(n:ℤ)) ∧
    Function.Injective (fun p : Fin (n+1) => coeff (poly n p)) ∧
    FamilyPoly.Span (poly n n) (7*(n:ℤ)+6) := by
  refine ⟨?_, ?_, span n h⟩
  · intro p
    have e : p.val ≤ n := by omega
    exact ⟨single_circle _ _ (cycle (FamilyPoly.lastHand p) (FamilyPoly.hands n p)),
      balls _ _ h e, moments _ _ h e⟩
  · intro p q eq
    exact Fin.ext (different (n := n) (by omega) (by omega) (congrFun eq))

end Series

end Jones.Arborescent.Pillow.Geometry.Diagram
