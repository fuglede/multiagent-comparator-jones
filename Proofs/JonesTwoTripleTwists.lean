import Init.Grind

/-!
# Extreme degrees for words in two triple twists

Use twice the t-degree, so each normalized letter has weights ±3k.
The two transition weights are the t-degrees of H and 1-H.
See notes/jones-two-triple-twists.md for the two-plane reduction.
-/

namespace Jones.TwoTriples

structure Weights where
  d : Int
  e : Int
  dl : -2 ≤ d
  el : -2 ≤ e
  shape : (d = e ∧ 0 ≤ d) ∨ (d ≤ 0 ∧ e = 0) ∨ (d = 0 ∧ e ≤ 0)

structure Site where
  k : Int
  nz : k ≠ 0
  useP : Bool

def edge (w : Weights) (a b : Bool) : Int := if a = b then w.d else w.e
def diff (a b : Bool) : Int := if a = b then 0 else 1
def best (k : Int) : Bool := decide (k < 0)
def opt (x : Site) : Site := { x with useP := best x.k }
def rev (x : Site) : Site := ⟨-x.k, by have := x.nz; omega, !(best x.k)⟩
def score (x : Site) : Int := if x.useP then -3*x.k else 3*x.k
def miss (x : Site) : Int := diff x.useP (best x.k)
def errors (l : List Site) : Int := (l.map miss).sum

def path (w : Weights) (a b : Bool) : List Site → Int
  | [] => edge w a b
  | x :: l => edge w a x.useP + score x + path w x.useP b l

def cycle (w : Weights) (x : Site) (l : List Site) : Int :=
  score x + path w x.useP x.useP l

variable (w : Weights)

private theorem local_edge (a b c d : Bool) :
    edge w a b ≤ edge w c d + 2*diff a c + 2*diff b d := by
  have := w.dl
  have := w.el
  have := w.shape
  unfold edge diff
  split <;> split <;> split <;> split <;> first | omega | grind only

private theorem local_site (x : Site) :
    score x + 6*miss x ≤ score (opt x) := by
  have := x.nz
  simp only [score, miss, diff, opt, best]
  cases h : x.useP <;> by_cases k : x.k < 0 <;> simp [k] <;> omega

/-- Each departure from the preferred path loses at least two degrees,
even allowing the two outside states to change at a cost of two each. -/
theorem path_bound (l : List Site) (a b c d : Bool) :
    path w a b l + 2*errors l ≤
      path w c d (l.map opt) + 2*diff a c + 2*diff b d := by
  induction l generalizing a c with
  | nil => simpa [path, errors] using local_edge w a b c d
  | cons x l ih =>
    have step := ih x.useP (opt x).useP
    have link := local_edge w a x.useP c (opt x).useP
    have val := local_site x
    simp only [List.map_cons, path, errors, List.sum_cons, miss, opt] at *
    omega

theorem cycle_bound (x : Site) (l : List Site) :
    cycle w x l + 2*errors (x::l) ≤ cycle w (opt x) (l.map opt) := by
  have := path_bound w l x.useP x.useP (opt x).useP (opt x).useP
  have := local_site x
  simp only [cycle, errors, List.map_cons, List.sum_cons, miss, opt] at *
  omega

theorem error_pos (l : List Site) (h : l ≠ l.map opt) : 0 < errors l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons x l ih =>
    simp only [List.map_cons] at h
    have nonneg : 0 ≤ errors l := by
      clear h ih
      induction l with
      | nil => exact Int.le_refl 0
      | cons y l hyp =>
        change 0 ≤ miss y + errors l
        unfold miss diff
        split <;> omega
    change 0 < miss x + errors l
    by_cases same : x.useP = best x.k
    · have eq : x = opt x := by unfold opt; rw [← same]
      have := ih (fun e => h (congr (congrArg List.cons eq) e))
      simp [miss, diff, same]
      omega
    · simp [miss, diff, same]; omega

private theorem vertex (x : Site) : 6 ≤ score (opt x) + score (rev x) := by
  have := x.nz
  by_cases k : x.k < 0 <;> simp [score,opt,rev,best,k] <;> omega

private theorem single (a b : Bool) : max 0 w.d - 2 ≤ edge w a b := by
  have := w.dl
  have := w.el
  have := w.shape
  unfold edge
  split <;> omega

private theorem ends (a b : Bool) : 2*max 0 w.d - 2 ≤ edge w a b + edge w (!a) b := by
  have := w.dl
  have := w.el
  have := w.shape
  cases a <;> cases b <;> simp [edge] <;> omega

private theorem tail (l : List Site) (a b : Bool) :
    2*max 0 w.d - 2 + 2*(l.length : Int) ≤
      path w a b (l.map opt) + path w (!a) b (l.map rev) := by
  induction l generalizing a with
  | nil => simpa [path] using ends w a b
  | cons x l ih =>
    have step := ih (best x.k)
    have := single w a (best x.k)
    have := single w (!a) (!(best x.k))
    have := vertex x
    simp only [List.map_cons, path, opt, rev, List.length_cons, Int.natCast_add,
      Int.natCast_one] at *
    omega

/-- The gap between the two extremes beats the empty-word value,
for either choice of the outside states. -/
theorem open_span (x : Site) (l : List Site) (a b : Bool) :
    2*max 0 w.d + 2*((x::l).length : Int) ≤
      path w a b ((x::l).map opt) + path w a b ((x::l).map rev) := by
  have step := tail w l (best x.k) b
  have link : 2*max 0 w.d - 2 ≤ edge w a (best x.k) + edge w a (!(best x.k)) := by
    have := ends w (best x.k) a
    simpa [edge, eq_comm] using this
  have := vertex x
  simp only [List.map_cons, path, opt, rev, List.length_cons, Int.natCast_add,
    Int.natCast_one] at *
  omega


/-- Record an edge by its A and B ends in that order, independently
of its orientation around the cycle. Each vertex thus occurs twice. -/
abbrev Link := Site × Site

def weight (z : Link) : Int :=
  score (opt z.1) + score (opt z.2) + 2*edge w (best z.1.k) (best z.2.k)

def along (w : Weights) (positive : Bool) (a : Int) : Int :=
  if decide (w.d < 0) = positive then -2*a else 2*a

def signed (p : Bool) (b : Int) := if p then b else -b

private theorem tilt (z : Link) (p : Bool) :
    1 + along w p z.1.k + 3*signed p z.2.k ≤ weight w z := by
  have := z.1.nz
  have := z.2.nz
  have := w.dl
  have := w.el
  have := w.shape
  cases p <;> by_cases a : z.1.k < 0 <;> by_cases b : z.2.k < 0 <;>
    simp [weight, opt, score, signed, along, edge, best, a, b] <;> split <;> omega

def totalA (l : List Link) := (l.map (fun z => z.1.k)).sum
def totalB (l : List Link) := (l.map (fun z => z.2.k)).sum
def degree (l : List Link) := (l.map (weight w)).sum

theorem cycle_tilt (l : List Link) (p : Bool) :
    (l.length : Int) + along w p (totalA l) + 3*signed p (totalB l) ≤ degree w l := by
  induction l with
  | nil => simp [degree,totalA,totalB,along,signed]
  | cons x l ih =>
    have := tilt w x p
    simp only [degree,totalA,totalB,List.map_cons,List.sum_cons,List.length_cons,
      Int.natCast_add,Int.natCast_one,along,signed] at *
    cases p <;> by_cases y : w.d < 0 <;> simp [y] at * <;> omega

/-- If the A-exponents sum to zero the degree strictly beats the
degree of a single B power with the same signed B-exponent. -/
theorem balanced (l : List Link) (hne : l ≠ []) (h : totalA l = 0) :
    3*((totalB l).natAbs : Int) < degree w l := by
  have pos : 0 < l.length := List.length_pos_iff.mpr hne
  have u := cycle_tilt w l true
  have v := cycle_tilt w l false
  simp [h, along, signed] at u v
  omega

theorem free (x : Link) (l : List Link) : 0 < degree w (x::l) := by
  have pos := cycle_tilt w (x::l) true
  have neg := cycle_tilt w (x::l) false
  by_cases t : w.d < 0 <;> simp [along, signed,t] at pos neg <;> omega

end Jones.TwoTriples
