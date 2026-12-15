import Init.Grind

/-!
# Arithmetic for the integral checkerboard lift

See notes/jones-checkerboard-lift.md. The checkerboard construction,
existence of the signing, and the Gram argument are on paper.
-/

namespace Jones.CheckerboardLift
open Lean.Grind

/-- U and W have u and w edges. The oriented state selects U.
Switch i of its edges and j of W, giving a selection of rank t. -/
theorem stateOrder (r u w a i j t g s h : Int)
    (oriented : s = r+1+u-2*a)
    (genus : 2*g = u+w+1-s)
    (exponent : 2*h = i+j-s+(r+1+(u-i+j)-2*t)) :
    2*g = a+(w-(r-a)) ∧ h = j+a-t ∧
    (u-i+w-j)+2*h-2*g = r+(u-i+j)-2*t := by
  omega

/-- At a spanning tree the number of omitted crossings is even
and the state and incidence determinants have matching signs
after the eliminated block of size 2(r-a). -/
theorem treeSign (r u w a i j g h : Int)
    (size : 2*g = 2*a+w-r) (tree : u-i+j = r)
    (order : h = j+a-r) :
    (u-i+w-j) % 2 = 0 ∧ h = a-(u-i) ∧
    (r-(u-i)+(r-a)) % 2 = h % 2 := by
  omega

/-- The diagonal contribution and off-diagonal entry of the
sum of signed differences over an opposite support of size k. -/
theorem oppositeSupport (k x y : Int) (hx : x*x = 1) :
    (k-1)*x*x = k-x*x ∧ x*(-y) = -(x*y) := by
  grind

/-- In a repeated projection a basis index meets at most j
earlier and k-j later neighbors. -/
theorem repeated (k j earlier later cost len : Int)
    (left : earlier ≤ j) (right : later ≤ k-j) (charge : cost ≤ k-1)
    (long : 2*k-1 ≤ len) (size : 3 ≤ k) :
    1 ≤ len-cost ∧ earlier+later ≤ len-cost ∧
    (2*k+1 ≤ len → 2 ≤ len-cost-(earlier+later)) := by
  omega

end Jones.CheckerboardLift
