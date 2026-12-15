import Proofs.JonesTriangleTree

/-!
# Determinant cuts in a tree of triangles

Integer identities for (3), the small pairs from (4), the block
and vertex estimates, and the final bound of jones-triangle-determinant.md.
The coefficient calculations and graph induction are on paper.
-/

namespace Jones.TriangleDeterminant
open Lean.Grind Jones.TriangleTree

structure Pair where
  p : Int
  d : Int
deriving DecidableEq

def join (u v : Pair) : Pair := ⟨u.p*v.p, u.p*v.d+u.d*v.p⟩
def close (x : Int) (u : Pair) := (1-4*x)*u.p-2*u.d
def bridge (u : Pair) : Pair := ⟨u.p-2*u.d, 4*u.d⟩
def shortTriangle (u v : Pair) : Pair :=
  let mix := u.d*v.p+u.p*v.d
  ⟨21*u.p*v.p-10*mix+4*u.d*v.d, -56*u.p*v.p+36*mix-16*u.d*v.d⟩

theorem divisor (x k : Int) (u v : Pair) (a : k ∣ u.p) (b : k ∣ u.d) :
    k ∣ close x (join u v) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  refine ⟨close x (join ⟨a,b⟩ v), ?_⟩
  unfold close join
  simp only [ha, hb]
  grind

theorem shared (x k : Int) (u v exterior : Pair) (a : k ∣ u.p) (b : k ∣ v.p) :
    k ∣ close x (join (join u v) exterior) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  apply divisor
  · exact ⟨a*v.p, by simp only [join, ha]; grind⟩
  · exact ⟨a*v.d+u.d*b, by simp only [join, ha, hb]; grind⟩

def bare : Pair := ⟨1,0⟩
def mark : Pair := bridge ⟨1,2⟩

theorem entries :
    mark = ⟨-3,8⟩ ∧
    shortTriangle bare bare = ⟨21,-56⟩ ∧
    shortTriangle mark bare = ⟨-143,456⟩ ∧
    shortTriangle mark mark = ⟨925,-3256⟩ ∧
    bridge (shortTriangle bare bare) = ⟨133,-224⟩ ∧
    bridge (shortTriangle mark bare) = ⟨-1055,1824⟩ ∧
    bridge (shortTriangle mark mark) = ⟨7437,-13024⟩ := by decide

theorem localDivisors (x : Int) (v : Pair) :
    7 ∣ close x (join (shortTriangle bare bare) v) ∧
    37 ∣ close x (join (shortTriangle mark mark) v) ∧
    143 ∣ close x (join (join (shortTriangle mark bare) (shortTriangle mark bare)) v) ∧
    1055 ∣ close x (join (join (bridge (shortTriangle mark bare))
      (bridge (shortTriangle mark bare))) v) := by
  refine ⟨divisor _ _ _ _ ?_ ?_, divisor _ _ _ _ ?_ ?_,
    shared _ _ _ _ _ ?_ ?_, shared _ _ _ _ _ ?_ ?_⟩ <;> decide

def triTable (i j : Int) : Int :=
  if j = 0 then 8
  else if j = 1 then (if i = 0 then -35 else if i = 1 then -32 else -5)
  else if i = 0 then -32 else if i = 1 then -7 else 8

def bridgeTable (i j : Int) : Int := -2*i*j

def rootCharge (h : Int) := 12*h*h-28*h

theorem tables (i j k : Int) (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (hj : j = 0 ∨ j = 1) (hk : k = 0 ∨ k = 1) :
    newTriangle i j k + 24 +
      (if i = 2 then rootCharge (1-j-k) else newChild i (1-j-k)) = triTable i (j+k) ∧
    newBridge i j + (if i = 2 then rootCharge (-j) else newChild i (-j)) = bridgeTable i j := by
  rcases hi with e | e | e <;> rcases hj with f | f <;> rcases hk with g | g <;>
    subst i j k <;> decide

/-- Upper bound for an unmarked vertex including its positive children. -/
def estimate (h a b : Int) := 8*a - (48*a+24*b-interaction h a b)

theorem low (h a b : Int) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hh : h = 0 ∨ h = -1) :
    estimate h a b ≤ 0 ∧
    (0 < a+b → estimate h a b ≤ if h = 0 then -24 else -16) := by
  unfold estimate interaction
  have sq := Int.sq_nonneg (h+a-b)
  rcases hh with e | e <;> subst h
  · by_cases s : a = 0 ∧ b = 1
    · obtain ⟨ha,hb⟩ := s
      subst a b
      decide
    omega
  · by_cases z : a = 0
    · subst a
      have := Int.sq_nonneg b
      grind
    omega

theorem one (a b : Int) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    estimate 1 a b ≤ 0 ∧ (-8 < estimate 1 a b → a = 0 ∧ b ≤ 1) := by
  unfold estimate interaction
  have sq := Int.sq_nonneg (1+a-b)
  by_cases z : a = 0 ∧ b = 0
  · obtain ⟨ha,hb⟩ := z
    subst a b
    decide
  omega

theorem negativeTwo (a b : Int) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    estimate (-2) a b ≤ 8 ∧ (0 < estimate (-2) a b → a = 1 ∧ b = 0) := by
  unfold estimate interaction
  have sq := Int.sq_nonneg (-2+a-b)
  by_cases big : 2 ≤ a
  · omega
  have small : a = 0 ∨ a = 1 := by omega
  rcases small with e | e <;> subst a
  · have := Int.mul_nonneg b0 (show 0 ≤ b+4 by omega)
    grind
  · have := Int.mul_nonneg b0 (show 0 ≤ b+2 by omega)
    grind

/-- A positive child of a mark would have two unmarked children
of incoming value zero. If both have plain descendants, A0 is forbidden. -/
theorem childOfMark (long left right : Int)
    (l : 0 ≤ long) (s : left ≤ 0) (t : right ≤ 0)
    (noBare : 26 ≤ long ∨ left ≤ -24 ∨ right ≤ -24) :
    8-long+left+right ≤ -16 := by omega

def markedEstimate (h a b : Int) :=
  -16*a-(28*a+15*b+newParent 1 h-interaction h a b)

theorem markedBound (h a b : Int) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    markedEstimate h a b ≤ 0 ∧
    (h = -2 → markedEstimate h a b ≤ -16) ∧
    (h = -1 → markedEstimate h a b ≤ -15) ∧
    (h = 0 → 0 < a+b → markedEstimate h a b ≤ -8) := by
  have bound : markedEstimate h a b ≤ -16*a := by
    have := newMarked h a b a0 b0
    unfold markedEstimate
    omega
  by_cases pos : 0 < a
  · omega
  have ha : a = 0 := by omega
  subst a
  refine ⟨by omega, ?_, ?_, ?_⟩
  all_goals
    intro e
    subst h
    unfold markedEstimate newParent interaction
    have : b ≤ b^2 := by
      by_cases z : b = 0
      · subst b; decide
      have := Int.mul_nonneg b0 (show 0 ≤ b-1 by omega)
      grind
    simp only [↓reduceIte, Int.reduceEq]
    grind

theorem finalBound (E δ score : Int) (twoBranches : score ≤ 2*8)
    (account : E ≤ -98+28*δ-12*δ^2+score) :
    E ≤ -66 := by
  have : 0 ≤ (δ-1)*(3*δ-4) := by
    by_cases le : δ ≤ 1
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact Int.mul_nonneg (by omega) (by omega)
  grind

end Jones.TriangleDeterminant
