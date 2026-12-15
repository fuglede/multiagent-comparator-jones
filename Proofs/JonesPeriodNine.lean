import Init.Grind

/-!
# Period nine

Arithmetic of notes/jones-period-nine.md. The level, square and
common-neighbor counts are the geometric inputs to these inequalities.
-/

namespace Jones.PeriodNine
open Lean.Grind

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have hn : 0 ≤ -x := by omega
  have := Int.mul_nonneg hn hn
  grind

private theorem consecutive (x : Int) : 0 ≤ x*(x-1) := by
  by_cases h : 1 ≤ x
  · exact Int.mul_nonneg (by omega) (by omega)
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ 1-x by omega)
  grind

theorem alternatives (i j : Int) (hj : 1 ≤ j) :
    30*(i*j-1) ≤ 18*i*(i-1)+27*j*(j-1) := by
  have := sq (i-j)
  have := consecutive (i-j)
  by_cases h : j ≤ 2
  · have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> grind
  have := sq (6*(i-j)+j-3)
  have := sq (j-3)
  grind

theorem perSquare (uses charge : Int) (multiplicity : uses ≤ 3)
    (bound : charge ≤ 54*uses) : charge ≤ 36+126 := by omega

theorem repeatedPair (l r extra : Int) (left : 1 ≤ l) (right : 1 ≤ r)
    (nonneg : 0 ≤ extra) (small : l = 1 → r = 1 → 6 ≤ extra) :
    126*l*r ≤ 30*(l*r*(l+r-2)+l*(l-1)+r*(r-1))+60*(l+r)+extra := by
  have := consecutive (l-1)
  have := consecutive (r-1)
  have := sq (l-r)
  have prod := Int.mul_nonneg (show 0 ≤ l-1 by omega) (show 0 ≤ r-1 by omega)
  have := Int.mul_nonneg prod (show 0 ≤ l+r-2 by omega)
  by_cases h : l+r ≤ 2
  · have : 6 ≤ extra := small (by omega) (by omega)
    grind
  grind

theorem finish (score t q p s₄ s₅ S W D : Int)
    (base : score ≤ 30*s₅-36*s₄-96*W-60*D)
    (charge : 30*s₅ ≤ 30*p+36*s₄+126*S)
    (reuse : 126*S ≤ 96*W+60*D)
    (patterns : p ≤ 9) (triangles : p ≤ t) (wheel : t+4 ≤ 2*q) :
    score < 48+6*t+30*q := by omega

end Jones.PeriodNine
