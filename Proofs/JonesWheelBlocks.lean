import Proofs.JonesPartialTwoTrees

/-!
# Reusing edges when triangles form a cycle basis

Arithmetic in notes/jones-wheel-blocks.md. The graph-theoretic
and color-sum inputs are proved on paper.
-/

namespace Jones.WheelBlocks
open Jones.PartialTwoTrees
open Lean.Grind

theorem wheel :
    4*30 - 12*36 - 2*60 + 4*24 + 4*48 - 48 = (-192 : Int) ∧
    4*(-18)-2*60 = (-192 : Int) := by decide

theorem correction (c : Int) : 60*c-18*c*(c-1) ≤ 84 := by
  by_cases h : c ≤ 2
  · have := Int.mul_nonneg (show 0 ≤ 2-c by omega) (show 0 ≤ 42-18*c by omega)
    grind
  have := Int.mul_nonneg (show 0 ≤ c-2 by omega) (show 0 ≤ 18*c-42 by omega)
  grind

theorem inBlock (s p c : Int) (rank : c+p+1 ≤ s) (paths : 0 < p) :
    (c = 0 → 30*p < 48+6*s+30*(s-1)) ∧
    (0 < c → 84+30*p < 48+6*s+30*(s-1)) := by omega

theorem betweenBlocks (s p : Int) (triangles : 2 ≤ s) (rank : 2*p ≤ s+2) :
    30*p < 48+6*s+30*(s-1) := by omega

theorem oldEdges (s fresh one two three : Int)
    (triangles : s = 1+fresh+one+two+three)
    (rank : s = 1+fresh+2*one+two) : one = three := by omega

def d (r u : Int) := if r = 0 then 12*absZ u else -3*u
def f (r u : Int) := if u < 0 then -(12-9*r)*u else (24+7*r)*u
def relax (r h : Int) := if h ≤ -2 then 36-8*r else g r h

theorem change (r h : Int) (bit : r = 0 ∨ r = 1) :
    relax r h - relax r (h+1) ≤ 24+7*r ∧
    relax r h - relax r (h-1) ≤ 12-9*r := by
  unfold relax g absZ
  omega

/-- The order on the reused edges is ij, ik, jk. -/
def reuse (T E₁ E₂ E₃ L l : Int) (inc : Int → Int → Int) (i j k : Int) :=
  T - E₁ + L + (if 2 ≤ l then L - E₂ else 0) + (if 3 ≤ l then L - E₃ else 0)
  + inc i (if l = 1 then 1-k else 1)
  + inc j (if l = 3 then 1 else 1-k)
  + inc k (if l = 1 then 1-i-j else if l = 2 then 1-j else 1)

def ordinaryD (i j k l : Int) :=
  reuse (tri i j k) (edge i j) (edge i k) (edge j k)
    (-102+12*(i+j+k+1)) l d i j k

def overlap (i j k l : Int) :=
  reuse (tri i j k) (edge i j) (edge i k) (edge j k)
    (-84+12*(i+j+k+2)) l d i j k

def ordinaryE (i j k l : Int) :=
  reuse (triE i j k+48) (edgeE i j) (edgeE i k) (edgeE j k)
    (-104+12*(i+j+k+1)) l d i j k

def rootE (i j k l : Int) :=
  reuse (triE i j k+24) (edgeE i j) (edgeE i k) (edgeE j k)
    (-104+12*(i+j+k+2)) l (fun r u => if r = 2 then -28*u else f r u) i j k

def bounds (g : Int → Int) (a b c : Int) :=
  g 1 ≤ a ∧ g 2 ≤ b ∧ g 3 ≤ c

instance (g : Int → Int) (a b c : Int) : Decidable (bounds g a b c) := by
  unfold bounds
  infer_instance

theorem allOrdinary (i j k : Int) (a : i = 0 ∨ i = 1) (b : j = 0 ∨ j = 1)
    (c : k = 0 ∨ k = 1) :
    bounds (ordinaryD i j k) (-57) (-129) (-201) ∧
    bounds (overlap i j k) (-27) (-69) (-111) ∧
    bounds (ordinaryE i j k) (-13) (-91) (-169) ∧
    bounds (rootE i j k) 6 (-57) (-55) := by
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    subst i j k <;> decide

theorem atRoot (j k : Int) (b : j = 0 ∨ j = 1) (c : k = 0 ∨ k = 1) :
    reuse (tri (-1) j k) (edge (-1) j) (edge (-1) k) (edge j k)
        (-102+12*(j+k)) 2 (fun r u => if r = -1 then 0 else d r u) (-1) j k ≤ -162 ∧
    rootE 2 j k 2 ≤ -48 := by
  rcases b with b | b <;> rcases c with c | c <;> subst j k <;> decide

theorem combine (a b c : Int) (n : 0 ≤ a) (m : 0 ≤ b) (paired : a = c) :
    -13*a-91*b-169*c ≤ -44*(a+b+c)-13*c-30*b ∧
    6*a-48*b-55*c ≤ -18*(a+b+c)-13*c-30*b ∧
    -27*a-69*b-111*c ≤ -24*(a+b+c)-13*c-30*b ∧
    -57*a-129*b-201*c ≤ -33*(a+b+c)-13*c-30*b := by omega

def saving (u : Int) := 13*(u/2)+30*(u%2)

theorem savings (b c u : Int) (m : 0 ≤ b) (n : 0 ≤ c) (reuse : u = 2*c+b) :
    0 ≤ saving u ∧ saving u ≤ 13*c+30*b ∧ saving u ≤ 30*u := by
  unfold saving
  omega

theorem block (m n s u : Int) (rank : m-n+1 = s) (cycles : u = 3*s-2*m+n) :
    u = s-n+2 ∧ 3*s-m = s-1+u := by omega

theorem withWheels (t f wheels loss : Int)
    (shared : 3 ≤ f) (present : 1 ≤ wheels) (nonneg : 0 ≤ loss)
    (one : wheels = 1 → loss = saving 1)
    (score : 82+26*f+102*wheels+loss ≤ 8*t) : 37 ≤ t := by
  unfold saving at *
  omega

theorem threshold (t s : Int) (wheelInBlock : 3 ≤ s) (few : t ≤ 19) :
    8*t-82-26*s < 0 := by omega

end Jones.WheelBlocks
