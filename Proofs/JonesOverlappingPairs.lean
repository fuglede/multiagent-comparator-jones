import Proofs.JonesTriangleTree

/-!
# Overlapping attachments of small outside components

Numerical parts of notes/jones-overlapping-pairs.md. The graph reduction,
the identities of color sums and the classification of connected terms
in the Taylor expansion remain paper arguments.
-/

namespace Jones.OverlappingPairs
open Lean.Grind
open Jones.TriangleTree

theorem excess (rank triangles d cost slack : Int)
    (low : triangles ≤ rank) (link : 1 ≤ d) (nonneg : 0 ≤ cost)
    (rest : 0 ≤ slack)
    (budget : 4*(rank-triangles)+4*d+4*cost+slack = 4) :
    rank = triangles ∧ d = 1 ∧ cost = 0 ∧ slack = 0 := by omega

theorem addedVertex (m n triangles marks : Int) (sum : n+marks+2 = m)
    (rank : m-n+1 = triangles) :
    marks = triangles-3 := by omega

/-- An edge of effective length a can have k=a+1 triple labels
if one pair label is subtracted. Both outer lengths are odd in this case. -/
theorem copies (a u v k : Int) (odd : a % 2 = 1)
    (left : u % 2 = 1) (right : v % 2 = 1)
    (p : k ≤ a+1) (l : k ≤ u) (r : k ≤ v) :
    k ≤ a+u+v-2*k := by omega

/-- Sum the contributions from all-active configurations and the two
possible inactive vertices. -/
theorem fiveEdges (a s : Int) :
    (-12)*2*12 + 12*(5*4+a+s) + 2*(-48-24*a)
      + 2*(-96-12*s) + 2*48 = 2*(-120-18*a-6*s) := by omega

theorem correction (a s k l w : Int) :
    (-120-18*a-6*s)+(24-3*s)+18*(k+l)+12*w =
      -96-9*(2*a+s-2*k-2*l)+12*w := by omega

/-- Charge child blocks as in the argument at x=0, reversing the
sign of the parent value for the unmarked estimate. -/
theorem noMark (h a b : Int) (lo : -2 ≤ h) (hi : h ≤ 1)
    (na : 0 ≤ a) (nb : 0 ≤ b) :
    interaction h a b ≤ 24*(a+b) + if h = -2 then 24 else 0 := by
  have eq : interaction h a b = interaction (-h) b a := by
    unfold interaction
    grind
  have := unmarked (-h) b a (by omega) (by omega) nb na
  omega

def charge (r h : Int) : Int :=
  if r = 0 then (if h = -2 then 24 else 0) else 12*h*h-3*h-24

theorem chargeBound (r h : Int) (bit : r = 0 ∨ r = 1)
    (lo : -2 ≤ h) (hi : h ≤ 1) :
    charge r h ≤ 30 ∧ (-1 ≤ h → charge r h ≤ 0) := by
  have choices : h = -2 ∨ h = -1 ∨ h = 0 ∨ h = 1 := by omega
  rcases choices with h | h | h | h <;> rcases bit with r | r <;>
    subst h r <;> decide

theorem bridge (r h : Int) (bit : r = 0 ∨ r = 1) (hi : h ≤ 1) :
    path 2 r + charge r (-2) ≤ 24 ∧
    (r = 1 → path 2 r + charge r (-2) + 24*h ≤ 6) := by
  rcases bit with e | e <;> subst r <;> unfold path charge <;> simp <;> omega

/-- The triangle at the root and the extra paths, including the
shared edge counted twice, at the smallest possible sum of lengths. -/
def extra (i j k : Int) : Int :=
  -96+12*(2+i+j+k)-36-path i j-48*2*k+48*(2+k)

theorem corner (i j k : Int) (a : i = 0 ∨ i = 1) (b : j = 0 ∨ j = 1)
    (c : k = 0 ∨ k = 1) :
    triangle 2 i j ≤ 6 ∧ triangle i j k ≤ 0 ∧
    triangle i j k + 54 - 12*(i+j+k) ≤ 0 ∧
    triangle 2 i j + extra i j k ≤ -6 := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    subst i j k <;> decide

theorem finish (t : Int) (enough : 3 ≤ t) :
    -30+24*(t-3)-33*t+3*24 < 0 ∧
    -30+24*(t-3)-33*(t-1)+6+60+6 < 0 ∧
    -30+24*(t-3)-33*(t-2)-6+60+6 < 0 := by omega

end Jones.OverlappingPairs
