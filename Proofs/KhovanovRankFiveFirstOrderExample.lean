import Proofs.KhovanovRankFiveFilteredExample

/-! The coefficient-two example can arise by ordinary cancellation in a
first-order filtered complex whose entries in each term are 0 or ±1. -/

namespace Jones.Khovanov.RankFiveFilteredExample.FirstOrder

open Generator

inductive Pair where
  | p | q | r | s | t
  deriving DecidableEq

open Pair

abbrev Node := Sum Generator (Pair × Bool)
abbrev Vector := Node → Int

def source (x : Pair) : Node := .inr (x,false)
def target (x : Pair) : Node := .inr (x,true)

def sourceDegree : Pair → Int × Int
  | p => (0,2)
  | q | r | s => (0,4)
  | t => (1,4)

def expandedDegree : Node → Int × Int
  | .inl x => degree x
  | .inr (x, false) => sourceDegree x
  | .inr (x, true) => ((sourceDegree x).1 + 1, (sourceDegree x).2)

abbrev expandedQuantum (x : Node) : Int := (expandedDegree x).2

def expanded (h : Int) (v : Vector) : Vector
  | .inl d => h * v (source q) - h * (v (source r) + v (source s))
  | .inl e => -h * v (source t)
  | .inr (p,true) => v (source p) + h * v (.inl a)
  | .inr (q,true) => v (source q) + h * v (source p)
  | .inr (r,true) => v (source r) + h * v (.inl b)
  | .inr (s,true) => v (source s) + h * v (.inl b)
  | .inr (t,true) => v (source t) + h * v (.inl c)
  | _ => 0

def inclusion (h : Int) (v : Generator → Int) : Vector
  | .inl x => v x
  | .inr (p,false) => -h * v a
  | .inr (q,false) => h^2 * v a
  | .inr (r,false) | .inr (s,false) => -h * v b
  | .inr (t,false) => -h * v c
  | .inr (_,true) => 0

def projection (h : Int) (v : Vector) : Generator → Int
  | d => v (.inl d) - h * v (target q) + h^2 * v (target p) + h * (v (target r) + v (target s))
  | e => v (.inl e) + h * v (target t)
  | x => v (.inl x)

def homotopy (h : Int) (v : Vector) : Vector
  | .inr (q,false) => v (target q) - h * v (target p)
  | .inr (x,false) => v (target x)
  | _ => 0

theorem expanded_square (h : Int) (v : Vector) : expanded h (expanded h v) = fun _ => 0 := by
  funext x
  rcases x with (x | ⟨x, bit⟩)
  · cases x <;> simp [expanded, source]
  · cases x <;> cases bit <;> simp [expanded, source]

theorem expanded_first_order (h : Int) (v : Vector) :
    expanded h v = fun x => expanded 0 v x + h * (expanded 1 v x - expanded 0 v x) := by
  have cancel (x y : Int) : x + y - x = y := by omega
  funext x
  rcases x with (x | ⟨x, bit⟩)
  · cases x <;> simp [expanded, Int.neg_mul, Int.mul_neg, Int.mul_sub]
  · cases x <;> cases bit <;> simp [expanded, cancel]

theorem expanded_coefficients (x y : Node) :
    let basis (t : Node) : Int := if t = x then 1 else 0
    let m₀ := expanded 0 basis y
    let m₁ := expanded 1 basis y - m₀
    (m₀ = 0 ∨ (m₀ = 1 ∧ (expandedDegree y).1 = (expandedDegree x).1 + 1 ∧
        expandedQuantum y = expandedQuantum x)) ∧
    (m₁ = 0 ∨ ((m₁ = 1 ∨ m₁ = -1) ∧ (expandedDegree y).1 = (expandedDegree x).1 + 1 ∧
        expandedQuantum y = expandedQuantum x + 2)) := by
  rcases x with (x | ⟨x, xb⟩) <;> rcases y with (y | ⟨y, yb⟩)
  · cases x <;> cases y <;> decide
  · cases x <;> cases y <;> cases yb <;> decide
  · cases x <;> cases xb <;> cases y <;> decide
  · cases x <;> cases xb <;> cases y <;> cases yb <;> decide

theorem inclusion_chain (h : Int) (v : Generator → Int) :
    expanded h (inclusion h v) = inclusion h (differential 2 h v) := by
  funext x
  rcases x with (x | ⟨x, bit⟩)
  · cases x <;>
      simp [expanded, inclusion, differential, source, Int.pow_succ, Int.mul_assoc,
        Int.mul_neg, Int.neg_mul, Int.mul_add, Int.sub_eq_add_neg] <;> omega
  · cases x <;> cases bit <;>
      simp [expanded, inclusion, differential, source, Int.pow_succ, Int.mul_assoc, Int.mul_neg, Int.neg_mul] <;> omega

theorem projection_chain (h : Int) (v : Vector) :
    projection h (expanded h v) = differential 2 h (projection h v) := by
  funext x
  cases x <;> simp [expanded, projection, differential, source, target, Int.pow_succ,
    Int.mul_assoc, Int.mul_add, Int.sub_eq_add_neg, Int.neg_mul] <;> omega

theorem projection_inclusion (h : Int) (v : Generator → Int) : projection h (inclusion h v) = v := by
  funext x
  cases x <;> simp [inclusion, projection, target]

theorem inclusion_projection (h : Int) (v : Vector) :
    inclusion h (projection h v) = fun x => v x - expanded h (homotopy h v) x - homotopy h (expanded h v) x := by
  funext x
  rcases x with (x | ⟨x, bit⟩)
  · cases x <;> simp [inclusion, projection, homotopy, expanded, source, target, Int.pow_succ,
      Int.mul_assoc, Int.mul_sub, Int.neg_mul] <;> omega
  · cases x <;> cases bit <;> simp [inclusion, projection, homotopy, expanded, source, target, Int.pow_succ,
      Int.mul_assoc, Int.mul_add, Int.neg_mul] <;> omega

theorem inclusion_preserves (h cutoff : Int) (v : Generator → Int)
    (support : ∀ x, quantum x < cutoff → v x = 0) :
    ∀ x, expandedQuantum x < cutoff → inclusion h v x = 0 := by
  rintro (x | ⟨x, bit⟩) below
  · exact support x below
  · cases bit
    · cases x
      case p =>
        change 2 < cutoff at below
        simp [inclusion, support a (by change 0 < cutoff; omega)]
      case q =>
        change 4 < cutoff at below
        simp [inclusion, support a (by change 0 < cutoff; omega)]
      case r =>
        change 4 < cutoff at below
        simp [inclusion, support b (by change 2 < cutoff; omega)]
      case s =>
        change 4 < cutoff at below
        simp [inclusion, support b (by change 2 < cutoff; omega)]
      case t =>
        change 4 < cutoff at below
        simp [inclusion, support c (by change 2 < cutoff; omega)]
    · cases x <;> rfl

theorem projection_preserves (h cutoff : Int) (v : Vector)
    (support : ∀ x, expandedQuantum x < cutoff → v x = 0) :
    ∀ x, quantum x < cutoff → projection h v x = 0 := by
  intro x below
  have keep : v (.inl x) = 0 := support (.inl x) below
  cases x
  case d =>
    change 6 < cutoff at below
    simp [projection, keep, support (target q) (by change 4 < cutoff; omega),
      support (target p) (by change 2 < cutoff; omega),
      support (target r) (by change 4 < cutoff; omega), support (target s) (by change 4 < cutoff; omega)]
  case e =>
    change 6 < cutoff at below
    simp [projection, keep, support (target t) (by change 4 < cutoff; omega)]
  all_goals exact keep

theorem homotopy_preserves (h cutoff : Int) (v : Vector)
    (support : ∀ x, expandedQuantum x < cutoff → v x = 0) :
    ∀ x, expandedQuantum x < cutoff → homotopy h v x = 0 := by
  rintro (x | ⟨x, bit⟩) below
  · cases x <;> rfl
  · cases bit
    · have kept : v (target x) = 0 := support (target x) below
      cases x
      case q =>
        change 4 < cutoff at below
        simp [homotopy, kept, support (target p) (by change 2 < cutoff; omega)]
      all_goals exact kept
    · cases x <;> rfl

theorem expanded_upper_boundary_iff (n : Int) :
    (∃ w, (∀ x, expandedQuantum x < 2 → w x = 0) ∧
      expanded 1 w = inclusion 1 (targetMultiple n)) ↔ (2 : Int) ∣ n := by
  rw [← upper_boundary_iff 2 n]
  constructor
  · rintro ⟨w,high,hw⟩
    refine ⟨projection 1 w, projection_preserves 1 2 w high,?_⟩
    rw [← projection_chain, hw, projection_inclusion]
  · rintro ⟨w,high,hw⟩
    exact ⟨inclusion 1 w, inclusion_preserves 1 2 w high, (inclusion_chain 1 w).trans (congrArg (inclusion 1) hw)⟩

theorem expanded_target_closed (n : Int) :
    expanded 1 (inclusion 1 (targetMultiple n)) = fun _ => 0 := by
  rw [inclusion_chain, target_closed]
  funext x
  rcases x with (x | ⟨x, bit⟩)
  · rfl
  · cases x <;> cases bit <;> rfl

private theorem expanded_add (h : Int) (u v : Vector) :
    expanded h (fun x => u x + v x) = fun x => expanded h u x + expanded h v x := by
  funext x
  rcases x with (x | ⟨x, bit⟩)
  · cases x <;> simp [expanded, Int.mul_add] <;> omega
  · cases x <;> cases bit <;> simp [expanded, Int.mul_add] <;> omega

private theorem expanded_double (h : Int) (v : Vector) :
    expanded h (fun x => 2 * v x) = fun x => 2 * expanded h v x := by
  simpa only [Int.two_mul] using expanded_add h v v

private theorem projection_double (h : Int) (v : Vector) :
    projection h (fun x => 2 * v x) = fun x => 2 * projection h v x := by
  funext x
  cases x <;> simp [projection, Int.two_mul, Int.mul_add] <;> omega

/-- The order-two upper class survives in the first-order presentation,
whose full boundary lattice is still saturated at two. -/
theorem expanded_saturated_at_two : IntegralRank.SaturatedAtTwo (expanded 1) := by
  intro u v twice
  have closed : expanded 1 u = fun _ => 0 := by
    have eq := expanded_square 1 v
    rw [twice, expanded_double] at eq
    funext x
    have atX := congrFun eq x
    change 2 * expanded 1 u x = 0 at atX
    omega
  have projected : differential 2 1 (projection 1 v) = fun x => 2 * projection 1 u x := by
    rw [← projection_chain, twice, projection_double]
  obtain ⟨w,hw⟩ := saturated_at_two 2 (projection 1 u) (projection 1 v) projected
  refine ⟨fun x => inclusion 1 w x + homotopy 1 u x, ?_⟩
  rw [expanded_add, inclusion_chain, hw, inclusion_projection, closed]
  funext x
  have zero : homotopy 1 (fun _ => 0) x = 0 := by
    rcases x with (x | ⟨x, bit⟩)
    · cases x <;> rfl
    · cases x <;> cases bit <;> rfl
  change u x - expanded 1 (homotopy 1 u) x - homotopy 1 (fun _ => 0) x +
    expanded 1 (homotopy 1 u) x = u x
  rw [zero]
  omega

end Jones.Khovanov.RankFiveFilteredExample.FirstOrder
