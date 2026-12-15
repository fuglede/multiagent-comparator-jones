import Proofs.JonesSparseTriangle

/-!
# Rooting a tree of triangles at an exceptional length

Arithmetic of notes/jones-triangle-tree.md. The Jones expansion,
the graph decomposition and the interpretation of the counts
remain on paper.
-/

namespace Jones.TriangleTree
open Lean.Grind
open Jones.SparseTriangle

/-- Count all marks as well as both possible exceptions. -/
theorem sumOfLabels (rs : List Int) (small : (rs.map cost).sum ≤ 2) :
    rs.sum = hits 1 rs + 2*hits 2 rs - hits (-1) rs := by
  induction rs with
  | nil => simp [hits]
  | cons r rs ih =>
    have bound := lowCost r
    have := nonnegative rs
    rw [List.map_cons, List.sum_cons] at small
    have tail := ih (by omega)
    unfold hits at tail ⊢
    rcases bound.2 (by omega) with ⟨e | e, c⟩ | ⟨e | e, c⟩ <;>
      subst r <;> simp <;> omega

theorem lengths (rs : List Int) (t N : Int) (n : 0 ≤ N)
    (total : rs.sum = t-1) (expense : (rs.map cost).sum+N = 2) :
    (N = 0 ∧ hits 2 rs = 1 ∧ hits (-1) rs = 0 ∧ hits 1 rs = t-3 ∧ 3 ≤ t) ∨
    (N = 0 ∧ hits 2 rs = 0 ∧ hits (-1) rs = 1 ∧ hits 1 rs = t) ∨
    (N = 2 ∧ hits 2 rs = 0 ∧ hits (-1) rs = 0 ∧ hits 1 rs = t-1) := by
  have := budget rs (by omega)
  have := sumOfLabels rs (by omega)
  unfold hits at *
  omega

def interaction (h a b : Int) := 12*(h^2+a+b-(h+a-b)^2)

theorem marked (h a b : Int) :
    interaction h a b ≤ 9*a+15*b+12*h^2-3*h := by
  unfold interaction
  by_cases pos : 0 < h+a-b
  · have := Int.mul_nonneg (show 0 ≤ h+a-b by omega) (show 0 ≤ 4*(h+a-b)-1 by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ b-a-h by omega) (show 0 ≤ 1-4*(h+a-b) by omega)
    grind

theorem unmarked (h a b : Int) (left : -1 ≤ h) (right : h ≤ 2)
    (pa : 0 ≤ a) (pb : 0 ≤ b) :
    interaction h a b ≤ 24*(a+b) + if h = 2 ∧ 0 < b then 24 else 0 := by
  unfold interaction
  have sq : 0 ≤ (h+a-b)^2 := Int.sq_nonneg _
  by_cases both : a+b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a b
    simp
  by_cases two : h = 2
  · subst h
    by_cases zero : b = 0
    · subst b
      have := Int.sq_nonneg a
      simp only [Int.lt_irrefl, and_false, ite_false]
      grind
    by_cases one : a+b = 1
    · have ha : a = 0 := by omega
      have hb : b = 1 := by omega
      subst a b
      decide
    omega
  have cases : h = -1 ∨ h = 0 ∨ h = 1 := by omega
  rcases cases with h | h | h <;> subst h <;> simp only [Int.reducePow] at * <;> omega

def path (i j : Int) := -12*i*j*(i+j-1)

def triangle (i j k : Int) :=
  let w := i+j+k
  (-66)+12*w*w+12*w + path i j + path i k + path j k - 24*(i*j+i*k+j*k)

def parentCharge (i h : Int) :=
  if i = 1 then 12*h*h-3*h else 0

def childCharge (i h : Int) : Int :=
  if h = 0 then 0 else if i = 0 then 24 else if h = 1 then 9 else 15

def ordinary (i j k : Int) :=
  triangle i j k + childCharge i (1-j-k) + parentCharge j (1-i-k)
    + parentCharge k (1-i-j) - 24*(j+k)

theorem blocks (i j k : Int) (a : i = 0 ∨ i = 1) (b : j = 0 ∨ j = 1)
    (c : k = 0 ∨ k = 1) :
    ordinary i j k ≤ -33 ∧
    path i j + childCharge i (-j) + parentCharge j (-i) - 24*j ≤ 0 := by
  rcases a with h | h <;> rcases b with e | e <;> rcases c with f | f <;>
    subst i j k <;> decide

/-- The extra 24 for unmarked children with h=2 is added in the sum. -/
theorem rootBlocks (j k : Int) (b : j = 0 ∨ j = 1) (c : k = 0 ∨ k = 1) :
    triangle (-1) j k + parentCharge j (2-k) + parentCharge k (2-j) - 24*(j+k)
      = (if j+k = 0 then -66 else if j+k = 1 then -36 else -84) ∧
    path (-1) j + parentCharge j 1 - 24*j = -27*j := by
  rcases b with h | h <;> rcases c with e | e <;> subst j k <;> decide

theorem strict (t A N B M U : Int) (positive : 0 < t)
    (n : 0 ≤ N) (b : 0 ≤ B) (m : 0 ≤ M) (children : U ≤ 2*A) (marks : U ≤ t) :
    -33*(t-A-N-B)-66*A+24*U-36*N-84*B-27*M+24*t+12*(A+B+M-(A-B-M)^2) < 0 := by
  have sq := Int.sq_nonneg (A-B-M)
  by_cases pos : 0 < A-B-M
  · have := Int.mul_nonneg (show 0 ≤ A-B-M by omega) (show 0 ≤ A-B-M-1 by omega)
    grind
  omega

/-- Reweight by a third of the fourth coefficient at a root with x = 3. -/
theorem newUnmarked (h a b : Int) (left : -2 ≤ h) (right : h ≤ 1)
    (pa : 0 ≤ a) (pb : 0 ≤ b) :
    interaction h a b ≤ 48*a+24*b := by
  by_cases ne : h = -2
  · subst h
    unfold interaction
    by_cases small : a ≤ 1
    · have := Int.mul_nonneg (show 0 ≤ 1-a+b by omega) (show 0 ≤ 3-a+b by omega)
      have := Int.mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ b+4-2*a by omega)
      have cases : a = 0 ∨ a = 1 := by omega
      rcases cases with ha | ha <;> subst a <;> grind
    have := Int.sq_nonneg (-2+a-b)
    omega
  have := unmarked h a b (by omega) (by omega) pa pb
  omega

def newParent (i h : Int) :=
  if i = 1 then (if h = -2 then 20 else 12*h^2-3*h) else 0

theorem newMarked (h a b : Int) (pa : 0 ≤ a) (pb : 0 ≤ b) :
    interaction h a b ≤ 28*a+15*b+newParent 1 h := by
  unfold newParent
  by_cases ne : h = -2
  · subst h
    simp only [↓reduceIte]
    unfold interaction
    by_cases small : a ≤ 1
    · have := Int.mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ b+4-2*a by omega)
      have cases : a = 0 ∨ a = 1 := by omega
      rcases cases with ha | ha <;> subst a <;> grind
    have := Int.sq_nonneg (-2+a-b)
    omega
  have := marked h a b
  omega

def newChild (i h : Int) : Int :=
  if h = 0 then 0 else if i = 0 then (if h = 1 then 48 else 24)
  else if h = 1 then 28 else 15

def newTriangle (i j k : Int) :=
  triangle i j k + 2-4*(i+j+k)+4*(i*j+i*k+j*k)
    + newParent j (1-i-k) + newParent k (1-i-j) - 24*(j+k)

def newBridge (i j : Int) := path i j + 4*i*j + newParent j (-i) - 24*j

theorem newBlocks (i j k : Int) (a : i = 0 ∨ i = 1) (b : j = 0 ∨ j = 1)
    (c : k = 0 ∨ k = 1) :
    newTriangle i j k + newChild i (1-j-k) ≤ -16 ∧
    newBridge i j + newChild i (-j) ≤ 0 := by
  rcases a with h | h <;> rcases b with e | e <;> rcases c with f | f <;>
    subst i j k <;> decide

theorem newRoot (j k : Int) (b : j = 0 ∨ j = 1) (c : k = 0 ∨ k = 1) :
    newTriangle 2 j k = (if j+k = 0 then 0 else if j+k = 1 then -29 else -56) ∧
    newBridge 2 j = -44*j := by
  rcases b with h | h <;> rcases c with e | e <;> subst j k <;> decide

theorem newBound (t A N B M : Int) (n : 0 ≤ N) (m : 0 ≤ M) :
    -26+24*(t-3)-16*(t-A-N-B)-29*N-56*B-44*M+12*(A+B+M-(A-B-M)^2) ≤ 8*t-82 := by
  have quadratic (s : Int) : 28*s-12*s^2 ≤ 16 := by
    have product : 0 ≤ (s-1)*(3*s-4) := by
      by_cases le : s ≤ 1
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact Int.mul_nonneg (by omega) (by omega)
    grind
  have := quadratic (A-B-M)
  omega

theorem many (t c4 c5 : Int) (four : c4 = 0) (five : c5 = 0)
    (bound : 3*c5-19*c4 ≤ 3*(8*t-82)) : 11 ≤ t := by omega

/-- The extra scalar is the only term equal to six modulo twelve
when every triangle has effective length one. -/
theorem congruence (c4 c5 triangles rest : Int)
    (other : rest % 12 = 0)
    (total : c5-c4 = -90-96*triangles+rest) : (c5-c4)%12 = 6 := by omega

theorem longEdge (a i j q : Int) (odd : a % 2 = 1) (multiple : q % 6 = 0) :
    ((1-a+2*i+2*j)*q)%12 = 0 := by
  have ha : a = 2*(a/2)+1 := by omega
  have hq : q = 6*(q/6) := by omega
  have eq : (1-a+2*i+2*j)*q = 12*((i+j-a/2)*(q/6)) := by grind
  rw [eq]
  omega

/-- Four times the loss relative to (9), before the long edge terms. -/
def loss (b k : Int) := 16*(b-1)+9*(b^2-1)-6*(k^2-k%2)

theorem lossBound (b k : Int) (copies : 0 ≤ k) (kb : k ≤ b)
    (length : b = 3 ∨ 5 ≤ b) :
    (b = 3 ∧ k ≤ 1 ∧ 4*26 ≤ loss b k) ∨
    (2 ≤ k ∧ 4*30 < loss b k + 4*3*8) ∨ 4*30 < loss b k := by
  unfold loss
  rcases length with h | h
  · subst b
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with c | c | c | c <;> subst k <;> decide
  · right
    right
    have := Int.mul_nonneg (show 0 ≤ b-k by omega) (show 0 ≤ b+k by omega)
    have := Int.mul_nonneg (show 0 ≤ b-5 by omega) (show 0 ≤ b+5 by omega)
    have : 0 ≤ k%2 := by omega
    grind

theorem fifteen (t totalLoss c4 : Int) (vanish : c4 = 0)
    (budget : totalLoss ≤ 8*t-82) (cost : 26 ≤ totalLoss)
    (small : totalLoss ≤ 30 → (c4-(-12-6*t+6))%12 = 0) : 15 ≤ t := by omega

end Jones.TriangleTree
