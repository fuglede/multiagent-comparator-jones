import Init.Grind

/-!
# Counting odd determinants by components

Arithmetic in notes/jones-seifert-squares.md. The matrix expansion,
the replacement of selected rows and Seifert surface realization
are paper arguments.
-/

namespace Jones.SeifertSquares
open Lean.Grind

theorem mergeCounts (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a+b+1 ≤ (a+1)*(b+1) := by
  have := Int.mul_nonneg ha hb
  have e : (a+1)*(b+1) = a*b+a+b+1 := by grind
  omega

theorem twoCounts (a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2*(a+b) ≤ (a+1)*(b+1) := by
  have := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)
  have e : (a+1)*(b+1) = (a-1)*(b-1)+2*(a+b) := by grind
  omega

theorem threeCounts (a b c : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    4*(a+b+c-1) ≤ (a+1)*(b+1)*(c+1) := by
  have h := Int.mul_le_mul_of_nonneg_right (twoCounts a b ha hb)
    (show 0 ≤ c+1 by omega)
  have t := Int.mul_nonneg (show 0 ≤ a+b-2 by omega) (show 0 ≤ c-1 by omega)
  have e : 2*(a+b)*(c+1) = 2*((a+b-2)*(c-1))+4*(a+b+c-1) := by grind
  omega

def sharpBound (g : Nat) : Nat :=
  if g = 1 then 3 else if g = 6 then 9 else 2*g-1

/-- v counts selected rows, c components with selections, and s
tight components. When c is one and k at most two, all tight
components must be on the side with selections. -/
theorem componentCount (g v s k c D : Nat)
    (genus : 0 < g) (size : 2*g = v+2*k) (small : k ≤ s)
    (tight : 3*s ≤ 2*g) (active : 1 ≤ c) (rows : c ≤ v)
    (loss : 3*s ≤ 2*k+2*c)
    (oneSide : c = 1 → k ≤ 2 → 3*s ≤ k+2)
    (one : c = 1 → v+1 ≤ D)
    (two : c = 2 → 2*v ≤ D)
    (many : 3 ≤ c → 4*v ≤ D+4)
    (odd : D % 2 = 1) : sharpBound g ≤ D := by
  unfold sharpBound
  split <;> try split
  all_goals omega

/-- Expand a four-by-four determinant along the first row. -/
private def detThree (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

private def detFour (a b c d e f g h i j k l m n o p : Int) : Int :=
  a*detThree f g h j k l n o p - b*detThree e g h i k l m o p
  + c*detThree e f h i j l m n p - d*detThree e f g i j k m n o

/-- The remaining four coordinates in genus six, and the example
with two tight pairs in genus two. -/
theorem smallDeterminants :
    detFour 2 (-2) 2 (-1)  (-2) 2 (-1) 0
            2 (-1) (-2) 2  (-1) 0 2 (-2) = 1 ∧
    detFour 2 2 1 0  2 2 0 1  1 0 (-2) 2  0 1 2 (-2) = 1 := by
  decide +kernel

end Jones.SeifertSquares
