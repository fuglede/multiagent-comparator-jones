import Init.Grind

/-!
# Separating a free word by one twist count

The letter p records the product of the meridians on one side of the
nested matching. A generator tagged true is conjugated by p^(-d).
The decoder lifts a path according to its current p exponent. This
proves injectivity on words whose prefix exponents lie in one window,
with equality defined directly by free cancellations and insertions.
-/

namespace Jones.RationalKernel

inductive Letter (α : Type) where
  | p : Bool → Letter α
  | gen : α → Bool → Letter α

open Letter

abbrev Word (α : Type) := List (Letter α)

variable {α : Type}

def flip : Letter α → Letter α
  | p b => p (!b)
  | gen x b => gen x (!b)

/-- Equality of words in the free group. -/
inductive Free : Word α → Word α → Prop
  | refl (a) : Free a a
  | cons (x) {a b} : Free a b → Free (x::a) (x::b)
  | cancel (x) (a) : Free (x::flip x::a) a
  | symm {a b} : Free a b → Free b a
  | trans {a b c} : Free a b → Free b c → Free a c

theorem Free.prefix (u : Word α) {v w} (h : Free v w) : Free (u++v) (u++w) := by
  induction u with
  | nil => exact h
  | cons x u ih => exact Free.cons x ih

def run (b : Bool) (d : Nat) : Word α := List.replicate d (p b)

theorem run_cancel (b : Bool) (d : Nat) (w : Word α) :
    Free (run b d ++ (run (!b) d ++ w)) w := by
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    unfold run
    rw [List.replicate_succ', List.replicate_succ, List.append_assoc]
    exact .trans (.prefix _ (.cancel (p b) _)) ih

def send (b : Bool) (d : Nat) (x : α) (s : Bool) (w : Word α) : Word α :=
  run b d ++ gen x s :: (run (!b) d ++ w)

theorem send_cancel (b : Bool) (d : Nat) (x : α) (s : Bool) (w : Word α) :
    Free (send b d x s (send b d x (!s) w)) w := by
  unfold send
  have h := run_cancel (!b) d (gen x (!s) :: (run (!b) d ++ w))
  simp only [Bool.not_not] at h
  exact .trans (.prefix _ (.cons _ h))
    (.trans (.prefix _ (.cancel (gen x s) _)) (run_cancel b d w))

def shift (b : Bool) : Int := if b then 1 else -1

/-- Replace y by p^(-d) x p^d, fixing p and the untagged x. -/
def encode (d : Nat) : Word (α × Bool) → Word α
  | [] => []
  | p b :: w => p b :: encode d w
  | gen (x, false) s :: w => gen x s :: encode d w
  | gen (x, true) s :: w => send false d x s (encode d w)

/-- The decoder does not have to be a group homomorphism. It only has
to respect free cancellations at every possible starting height. -/
def decode (lo : Int) (d : Nat) (h : Int) : Word α → Word (α × Bool)
  | [] => []
  | p b :: w => p b :: decode lo d (h + shift b) w
  | gen x s :: w =>
    if h < lo then send true d (x,true) s (decode lo d h w)
    else gen (x,false) s :: decode lo d h w

theorem decode_free (lo : Int) (d : Nat) (h : Int) {v w : Word α} (e : Free v w) :
    Free (decode lo d h v) (decode lo d h w) := by
  induction e generalizing h with
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih h)
  | trans _ _ ih jh => exact .trans (ih h) (jh h)
  | cons letter _ ih =>
    cases letter with
    | p b => exact .cons _ (ih _)
    | gen x s =>
      simp only [decode]
      split
      · exact .prefix _ (.cons _ (.prefix _ (ih h)))
      · exact .cons _ (ih h)
  | cancel letter a =>
    cases letter with
    | p b =>
      have back : h + shift b + shift (!b) = h := by cases b <;> simp [shift] <;> omega
      simp only [flip,decode,back]
      exact .cancel (p b) _
    | gen x s =>
      simp only [flip,decode]
      split
      · exact send_cancel true d (x,true) s _
      · exact .cancel (gen (x,false) s) _

theorem decode_run (lo : Int) (d : Nat) (h : Int) (b : Bool) (n : Nat) (w : Word α) :
    decode lo d h (run b n ++ w) =
    run b n ++ decode lo d (h + n * shift b) w := by
  induction n generalizing h with
  | zero => simp [run]
  | succ n ih =>
    have step : h + (↑(n+1 : Nat)) * shift b = h + shift b + n * shift b := by
      cases b <;> simp [shift] <;> omega
    rw [step]
    simp only [run,List.replicate_succ,List.cons_append,decode] at *
    rw [ih]

def Window (lo : Int) (d : Nat) (h : Int) : Word (α × Bool) → Prop
  | [] => lo ≤ h ∧ h < lo + d
  | p b :: w => (lo ≤ h ∧ h < lo + d) ∧ Window lo d (h + shift b) w
  | gen _ _ :: w => (lo ≤ h ∧ h < lo + d) ∧ Window lo d h w

theorem recover (lo : Int) (d : Nat) (h : Int) (u : Word (α × Bool))
    (bounds : Window lo d h u) : Free (decode lo d h (encode d u)) u := by
  induction u generalizing h with
  | nil => exact .refl _
  | cons letter u ih =>
    cases letter with
    | p b => exact .cons _ (ih _ bounds.2)
    | gen tag s =>
      obtain ⟨x,b⟩ := tag
      simp only [Window] at bounds
      have recov := ih h bounds.2
      cases b
      · have ge : ¬ h < lo := by omega
        simp only [encode, decode, ite_eq_right ge]
        exact .cons _ recov
      · have low : h + d * shift false < lo := by simp [shift]; omega
        have back : h + d * shift false + d * shift true = h := by simp [shift]; omega
        simp only [encode, send, decode_run, decode, ite_eq_left low, back, Bool.not_false]
        have mid := run_cancel false d (decode lo d h (encode d u))
        exact .trans (run_cancel false d _) (.cons _ (.trans mid recov))

/-- A single twist separates the entire window, even for unreduced words. -/
theorem separates {lo h : Int} {d : Nat} {u v : Word (α × Bool)}
    (hu : Window lo d h u) (hv : Window lo d h v)
    (e : Free (encode d u) (encode d v)) : Free u v :=
  .trans (.symm (recover lo d h u hu)) (.trans (decode_free lo d h e) (recover lo d h v hv))

def extremes (h : Int) : Word (α × Bool) → Int × Int
  | [] => (h,h)
  | p b :: w =>
    let e := extremes (h+shift b) w
    (min h e.1, max h e.2)
  | gen _ _ :: w => extremes h w

theorem extremes_bound (h : Int) (w : Word (α × Bool)) :
    (extremes h w).1 ≤ h ∧ h ≤ (extremes h w).2 := by
  induction w generalizing h with
  | nil => simp [extremes]
  | cons x w ih =>
    cases x with
    | p b => simp only [extremes]; omega
    | gen => exact ih h

theorem in_window (h lo : Int) (d : Nat) (w : Word (α × Bool))
    (l : lo ≤ (extremes h w).1) (r : (extremes h w).2 < lo+d) : Window lo d h w := by
  induction w generalizing h with
  | nil => exact ⟨l,r⟩
  | cons x w ih =>
    have bounds := extremes_bound h (x::w)
    have here : lo ≤ h ∧ h < lo+d := by omega
    cases x with
    | gen => exact ⟨here, ih _ l r⟩
    | p b =>
      simp only [extremes] at l r
      exact ⟨here, ih (h + shift b) (by omega) (by omega)⟩

def twists (w : Word (α × Bool)) : Nat :=
  ((extremes 0 w).2 - (extremes 0 w).1).toNat + 1

/-- The nonzero pair word in the compression quotient survives the filling. -/
theorem survives (w : Word (α × Bool)) (hne : ¬ Free w []) :
    ¬ Free (encode (twists w) w) [] := by
  intro e
  have b := extremes_bound 0 w
  have bound : (extremes 0 w).2 < (extremes 0 w).1 + twists w := by unfold twists; omega
  have hw := in_window 0 _ _ w (Int.le_refl _) bound
  have hz : Window (α := α) (extremes 0 w).1 (twists w) 0 [] := by
    simp only [Window]
    omega
  exact hne (separates hw hz e)

end Jones.RationalKernel
