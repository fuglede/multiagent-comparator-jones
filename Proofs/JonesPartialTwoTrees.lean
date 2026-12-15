import Proofs.JonesTriangleTree

/-!
# Partial 2-trees on negative crossing neighborhoods

Arithmetic of notes/jones-partial-two-trees.md and notes/jones-two-tree-blocks.md.
The graph reductions, the color expansion and the induction on blocks
are paper inputs.
-/

namespace Jones.PartialTwoTrees
open Lean.Grind
open Jones.TriangleTree

theorem fiveVertices :
    30-36 = (-6 : Int) ∧ 30-2*36+24 = (-18 : Int) ∧
    48+60-144-60 = (-96 : Int) ∧ -60+24 = (-36 : Int) ∧
    -8*3-4*(18-24) = (0 : Int) := by decide

theorem diamond (w : Int) (marks : w ≤ 4) :
    -96-18+12*w-36+48+12 ≤ -42 ∧
    (w ≤ 1 → -96-18+12*w-36+48 ≤ -90) := by omega

theorem upper (t z p e l q L R D : Int)
    (loss : l ≤ q) (cap : L ≤ 3*t)
    (inc : L ≤ z+2*t+l-p+e)
    (score : D ≤ -66*t-12*z+24*L-12*e-42*q+R) :
    D ≤ R-6*t-12*p-30*q := by omega

theorem sparseMarks (t w e l q L R D : Int)
    (loss : l ≤ q) (pos : 0 ≤ e)
    (inc : L ≤ 2*t+l+w)
    (score : D ≤ -66*t-24*w+24*L-12*e-90*q+R) :
    D ≤ R-18*t-66*q := by omega

theorem holes (t q p R : Int) (triangles : 2 ≤ t) (diamonds : 1 ≤ q)
    (cost : R ≤ 60 ∨ R ≤ 30+6*t ∨
      (R ≤ 78 ∧ 4 ≤ t ∧ 3 ≤ p) ∨ (R ≤ 90 ∧ 3 ≤ q)) :
    R < 18*t+66*q ∧ (2 ≤ p → R < 6*t+12*p+30*q) := by omega

theorem length (a k η Q : Int) (long : 3 ≤ a) (copies : k ≤ 2)
    (triangles : 0 ≤ η) (cost : 6 ≤ Q) :
    3*(3*k*(a-1)+6*k*η) ≤ (3*a+8*η)*Q := by
  have := Int.mul_nonneg (show 0 ≤ 2-k by omega) (show 0 ≤ a-1+2*η by omega)
  have := Int.mul_nonneg (show 0 ≤ 3*a+8*η by omega) (show 0 ≤ Q-6 by omega)
  grind

/-- Block terms with the sum of twelve times the local squares included. -/
def edge (i j : Int) := path i j + 12*(i*i+j*j)
def tri (i j k : Int) :=
  triangle i j k + 12*((1-i-j)^2+(1-j-k)^2+(1-k-i)^2)
def edgeE (i j : Int) := edge i j + 4*i*j
def triE (i j k : Int) :=
  tri i j k + 2-4*(i+j+k)+4*(i*j+i*k+j*k)

def absZ (h : Int) := if h < 0 then -h else h
def g (r h : Int) := if r = 0 then 12*absZ h else 3*h
def gE (r h : Int) := if h = -2 then 36-8*r else g r h

theorem absBounds (h : Int) : h ≤ absZ h ∧ -h ≤ absZ h ∧ absZ h ≤ h^2 := by
  have hh : h^2 = h*h := by grind
  unfold absZ
  by_cases pos : 0 < h
  · have := Int.mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ h-1 by omega)
    grind
  by_cases zero : h = 0
  · subst h
    decide
  have := Int.mul_nonneg (show 0 ≤ -h by omega) (show 0 ≤ -h-1 by omega)
  grind

theorem charge (h s w : Int) (left : -w ≤ s) (right : s ≤ w) :
    absZ h ≤ w+(h+s)^2 ∧ 3*(h+s) ≤ 12*(h+s)^2 := by
  have := absBounds (h+s)
  unfold absZ at *
  omega

theorem change (r h : Int) (bit : r = 0 ∨ r = 1) :
    g r h-g r (h+1) ≤ 12-15*r ∧ gE r h-gE r (h+1) ≤ 24+7*r := by
  unfold gE g absZ
  omega

/-- D = c5 - 6 c4. Ordinary triangle additions, including a possible
negative adjacent triangle when the parent is the new overlap vertex. -/
def addD (i j k : Int) :=
  tri i j k - edge i j - 24*k - g k (1-i-j) + (1-k)*24

theorem ordinaryD (i j k : Int) (a : i = 0 ∨ i = 1) (b : j = 0 ∨ j = 1)
    (c : k = 0 ∨ k = 1) :
    addD i j k - 102+12*(i+j+k+1) ≤ -72 ∧
    addD i j k - 84+12*(i+j+k+2) ≤ -24 ∧
    addD i j k - 15*(i+j)*(1-k) + 54-12*(i+j+k) - 84+12*(i+j+k+2) ≤ -24 := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    subst i j k <;> decide

theorem atMinusOne (j k : Int) (b : j = 0 ∨ j = 1) (c : k = 0 ∨ k = 1) :
    addD (-1) j k - 12*(1-k) - 102+12*(j+k) ≤ -72 := by
  rcases b with b | b <;> rcases c with c | c <;> subst j k <;> decide

theorem atTwo (j k : Int) (b : j = 0 ∨ j = 1) (c : k = 0 ∨ k = 1) :
    tri 2 j k - 12*(1-j-k)^2 - g j (-1-k) - g k (-1-j) - 24*(j+k) ≤ 6 := by
  rcases b with b | b <;> rcases c with c | c <;> subst j k <;> decide

/-- E = c5 - 19 c4/3. Include the triangle credit of 24. -/
def addE (i j k : Int) :=
  triE i j k - edgeE i j + 24-24*k-gE k (1-i-j)

theorem ordinaryE (i j k : Int) (a : i = 0 ∨ i = 1) (b : j = 0 ∨ j = 1)
    (c : k = 0 ∨ k = 1) :
    addE i j k + 48*(1-k) -104+12*(i+j+k+1) ≤ -44 ∧
    addE i j k + (48+7*(i+j))*(1-k) -104+12*(i+j+k+2) ≤ -18 := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    subst i j k <;> decide

theorem rootE (j k : Int) (b : j = 0 ∨ j = 1) (c : k = 0 ∨ k = 1) :
    triE 2 j k + 24-24*(j+k)-28*(1-j-k) - gE j (-1-k) - gE k (-1-j) ≤ 8 ∧
    addE 2 j k + (-4+7*j)*(1-k) -104+12*(3+j+k) ≤ -18 := by
  rcases b with b | b <;> rcases c with c | c <;> subst j k <;> decide

theorem multiple (s h : Int) (large : 2 ≤ s) (value : h ≤ s) :
    8-44*(s-1) ≤ -24 ∧ 8-44*(s-1) ≤ -16*h ∧ 8-18*(s-1) ≤ -10 := by omega

theorem high (h a b : Int) (ac : 0 ≤ a) :
    8*a ≤ 36*a+12*b-12*h+12*(h+a-b)^2 ∧
    0 ≤ 16*a+3*b-3*h+12*(h+a-b)^2 := by
  have := absBounds (h+a-b)
  omega

theorem threshold (t f : Int) (multiple : 1 ≤ f) (small : t ≤ 14)
    (vanish : 0 ≤ 8*t-82-26*f) :
    t = 14 ∧ f = 1 ∧ 8*t-82-26*f < 8 ∧ (-12-6*t+6)%12 ≠ 0 := by omega

end Jones.PartialTwoTrees
