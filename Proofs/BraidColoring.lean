import Statement

/-!
# Quandle colorings of braid closures

A coloring is a list of strand colors fixed by propagation through the
braid. A nonconstant fixed coloring will give a Markov nontriviality
certificate.
-/

namespace Jones.BraidColoring

/-- A right quandle with a specified inverse for each right translation. -/
structure Quandle (α : Type u) where
  over : α → α → α
  undo : α → α → α
  undo_over : ∀ x y, undo (over x y) y = x
  over_undo : ∀ x y, over (undo x y) y = x
  diagonal : ∀ x, over x x = x
  distribute : ∀ x y z, over (over x y) z = over (over x z) (over y z)

private theorem Quandle.undo_diagonal (q : Quandle α) (x : α) : q.undo x x = x := by
  simpa only [q.diagonal] using q.undo_over x x

/-- The positive local braid action and its inverse. -/
def crossing (q : Quandle α) : Sign → α → α → α × α
  | .positive, x, y => (y, q.over x y)
  | .negative, x, y => (q.undo y x, x)

private def atPosition (q : Quandle α) (s : Sign) : Nat → List α → List α
  | 0, x :: y :: xs =>
    let pair := crossing q s x y
    pair.1 :: pair.2 :: xs
  | i + 1, x :: xs => x :: atPosition q s i xs
  | _, xs => xs

private theorem length_atPosition (q : Quandle α) (s : Sign) (i : Nat) (xs : List α) :
    (atPosition q s i xs).length = xs.length := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons x tail => cases tail <;> rfl
  | succ i ih => cases xs <;> simp [atPosition, ih]

private theorem atPosition_cancel (q : Quandle α) (s : Sign) (i : Nat) (xs : List α) :
    atPosition q s.flip i (atPosition q s i xs) = xs := by
  induction i generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons x tail => cases tail with
      | nil => rfl
      | cons y ys => cases s <;>
          simp [atPosition, crossing, Sign.flip, q.undo_over, q.over_undo]
  | succ i ih => cases xs <;> simp [atPosition, ih]

private theorem atPosition_commute (q : Quandle α) (i j : Nat) (apart : i + 1 < j)
    (xs : List α) :
    atPosition q .positive j (atPosition q .positive i xs) =
      atPosition q .positive i (atPosition q .positive j xs) := by
  induction i generalizing j xs with
  | zero =>
    match j with
    | 0 | 1 => omega
    | j + 2 =>
      cases xs with
      | nil => rfl
      | cons x tail => cases tail <;> rfl
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs with
      | nil => rfl
      | cons x tail => simp only [atPosition, ih j (by omega) tail]

private theorem atPosition_braid (q : Quandle α) (i : Nat) (xs : List α)
    (valid : i + 2 < xs.length) :
    atPosition q .positive i (atPosition q .positive (i + 1) (atPosition q .positive i xs)) =
      atPosition q .positive (i + 1) (atPosition q .positive i
        (atPosition q .positive (i + 1) xs)) := by
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] | [_] | [_, _] => simp at valid
    | x :: y :: z :: tail =>
      change z :: q.over y z :: q.over (q.over x y) z :: tail =
        z :: q.over y z :: q.over (q.over x z) (q.over y z) :: tail
      rw [q.distribute x y z]
  | succ i ih =>
    cases xs with
    | nil => simp at valid
    | cons x tail => simp only [atPosition, ih tail (by simp at valid; omega)]

/-- Propagate endpoint colors in the order of the rows. -/
def propagate (q : Quandle α) : BraidWord n → List α → List α
  | [], xs => xs
  | c :: tail, xs => propagate q tail (atPosition q c.sign c.index.val xs)

@[simp] theorem length_propagate (q : Quandle α) (word : BraidWord n) (xs : List α) :
    (propagate q word xs).length = xs.length := by
  induction word generalizing xs with
  | nil => rfl
  | cons c tail ih => simp [propagate, ih, length_atPosition]

theorem propagate_append (q : Quandle α) (a b : BraidWord n) (xs : List α) :
    propagate q (a ++ b) xs = propagate q b (propagate q a xs) := by
  induction a generalizing xs with
  | nil => rfl
  | cons c tail ih => exact ih _

private theorem propagate_inj (q : Quandle α) (word : BraidWord n) {xs ys : List α}
    (h : propagate q word xs = propagate q word ys) : xs = ys := by
  induction word generalizing xs ys with
  | nil => exact h
  | cons c tail ih =>
    have he := ih h
    simpa only [atPosition_cancel] using congrArg (atPosition q c.sign.flip c.index.val) he

private theorem atPosition_replicate (q : Quandle α) (s : Sign) (i m : Nat) (x : α) :
    atPosition q s i (List.replicate m x) = List.replicate m x := by
  induction i generalizing m with
  | zero =>
    match m with
    | 0 | 1 => rfl
    | m + 2 =>
      cases s <;>
        simp [List.replicate_succ, atPosition, crossing, q.diagonal, q.undo_diagonal]
  | succ i ih =>
    cases m <;> simp [List.replicate_succ, atPosition, ih]

private theorem propagate_replicate (q : Quandle α) (word : BraidWord n) (m : Nat) (x : α) :
    propagate q word (List.replicate m x) = List.replicate m x := by
  induction word with
  | nil => rfl
  | cons c tail ih => simpa only [propagate, atPosition_replicate] using ih

/-- The local word relations act identically on every color assignment
of the appropriate strand count. -/
theorem propagate_artin (q : Quandle α) {a b : BraidWord n} (move : BraidStep a b)
    (xs : List α) (width : xs.length = n + 1) : propagate q a xs = propagate q b xs := by
  induction move generalizing xs with
  | cancel i s => exact atPosition_cancel q s i.val xs
  | commute i j gap => exact atPosition_commute q i.val j.val gap xs
  | braid i j adjacent =>
    simpa only [propagate, adjacent.symm] using
      atPosition_braid q i.val xs (by have bound := j.isLt; omega)
  | context front back move ih =>
    simp only [propagate_append]
    rw [ih (propagate q front xs) (by simpa using width)]

/-- No color occurs at every strand. -/
def Nonconstant (xs : List α) : Prop :=
  ∀ x : α, xs ≠ List.replicate xs.length x

private theorem nonconstant_propagate (q : Quandle α) (word : BraidWord n) (xs : List α) :
    Nonconstant (propagate q word xs) ↔ Nonconstant xs := by
  constructor
  · intro nonconstant x h
    apply nonconstant x
    simpa only [length_propagate, propagate_replicate] using congrArg (propagate q word) h
  · intro nonconstant x h
    rw [length_propagate, ← propagate_replicate q word xs.length x] at h
    exact nonconstant x (propagate_inj q word h)

/-- The closure has a fixed coloring with at least two distinct colors. -/
def HasColoring (q : Quandle α) (b : Braid) : Prop :=
  ∃ xs : List α, xs.length = b.gaps + 1 ∧ propagate q b.word xs = xs ∧ Nonconstant xs

private theorem coloring_cycle (q : Quandle α) (a b : BraidWord n) :
    HasColoring q ⟨n, a ++ b⟩ → HasColoring q ⟨n, b ++ a⟩ := by
  rintro ⟨xs, width, fixed, nonconstant⟩
  change propagate q (a ++ b) xs = xs at fixed
  rw [propagate_append] at fixed
  refine ⟨propagate q a xs, by simpa using width, ?_,
    (nonconstant_propagate q a xs).2 nonconstant⟩
  change propagate q (b ++ a) (propagate q a xs) = propagate q a xs
  rw [propagate_append, fixed]

private theorem atPosition_append (q : Quandle α) (s : Sign) (i : Nat)
    (xs ys : List α) (h : i + 1 < xs.length) :
    atPosition q s i (xs ++ ys) = atPosition q s i xs ++ ys := by
  induction i generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => simp at h
    | _ :: _ :: _ => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x tail =>
      simp only [List.cons_append, atPosition, ih tail (by simp at h; omega)]

private theorem atPosition_prefix (q : Quandle α) (s : Sign) (xs ys : List α) (i : Nat) :
    atPosition q s (xs.length + i) (xs ++ ys) = xs ++ atPosition q s i ys := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.length_cons, Nat.succ_add, List.cons_append, atPosition, ih]

/-- Propagate through a single crossing at the end of the given prefix. -/
theorem propagate_singleton_at (q : Quandle α) (c : Crossing n)
    (front back : List α) (x y : α) (gap : front.length = c.index.val) :
    propagate q [c] (front ++ x :: y :: back) =
      front ++ (crossing q c.sign x y).1 :: (crossing q c.sign x y).2 :: back := by
  change atPosition q c.sign c.index.val (front ++ x :: y :: back) = _
  rw [← gap, show front.length = front.length+0 from rfl, atPosition_prefix]
  rfl

private theorem propagate_widen (q : Quandle α) (word : BraidWord n)
    (xs ys : List α) (width : xs.length = n + 1) :
    propagate q (word.map Crossing.widen) (xs ++ ys) = propagate q word xs ++ ys := by
  induction word generalizing xs with
  | nil => rfl
  | cons c tail ih =>
    change propagate q (tail.map Crossing.widen) (atPosition q c.sign c.index.val (xs ++ ys)) =
      propagate q tail (atPosition q c.sign c.index.val xs) ++ ys
    rw [atPosition_append q c.sign c.index.val xs ys (by have bound := c.index.isLt; omega)]
    exact ih _ (by simpa only [length_atPosition] using width)

private theorem exists_last (xs : List α) {n : Nat} (h : xs.length = n + 1) :
    ∃ stem : List α, ∃ last : α, xs = stem ++ [last] ∧ stem.length = n := by
  have nonempty : xs ≠ [] := by rintro rfl; simp at h
  have eq := List.dropLast_concat_getLast nonempty
  have length := congrArg List.length eq
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at length
  exact ⟨xs.dropLast, xs.getLast nonempty, eq.symm, by omega⟩

private theorem fixed_stabilize (q : Quandle α) (word : BraidWord n) (s : Sign)
    (stem : List α) (x z : α) (width : stem.length = n) :
    propagate q (word.map Crossing.widen ++ [⟨Fin.last n, s⟩]) ((stem ++ [x]) ++ [z]) =
        (stem ++ [x]) ++ [z] ↔
      propagate q word (stem ++ [x]) = stem ++ [x] ∧ z = x := by
  let output := propagate q word (stem ++ [x])
  have len : output.length = n + 1 := by simp [output, width]
  obtain ⟨bottomStem, y, outputEq, prefixWidth⟩ := exists_last output len
  rw [propagate_append, propagate_widen q word (stem ++ [x]) [z] (by simp [width])]
  change atPosition q s n (output ++ [z]) = (stem ++ [x]) ++ [z] ↔
    output = stem ++ [x] ∧ z = x
  rw [outputEq, List.append_assoc, List.append_assoc, ← prefixWidth]
  have split := atPosition_prefix q s bottomStem ([y] ++ [z]) 0
  rw [Nat.add_zero] at split
  rw [split]
  have sameWidth : bottomStem.length = stem.length := prefixWidth.trans width.symm
  cases s
  · change bottomStem ++ [z, q.over y z] = stem ++ [x, z] ↔
      bottomStem ++ [y] = stem ++ [x] ∧ z = x
    constructor
    · intro h
      obtain ⟨stemEq, ends⟩ := List.append_inj h sameWidth
      have ⟨hx, hq⟩ := List.cons.inj ends
      have hy : y = z := by
        have hOver := (List.cons.inj hq).1
        simpa only [q.undo_over, q.undo_diagonal] using congrArg (fun c => q.undo c z) hOver
      exact ⟨by rw [stemEq, hy, hx], hx⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨rfl, hyn⟩ := List.append_inj h sameWidth
      obtain ⟨rfl, _⟩ := List.cons.inj hyn
      rw [q.diagonal]
  · change bottomStem ++ [q.undo z y, y] = stem ++ [x, z] ↔
      bottomStem ++ [y] = stem ++ [x] ∧ z = x
    constructor
    · intro h
      obtain ⟨stemEq, ends⟩ := List.append_inj h sameWidth
      have ⟨hq, hz⟩ := List.cons.inj ends
      have hy := (List.cons.inj hz).1
      have hx : z = x := by simpa only [hy, q.undo_diagonal] using hq
      exact ⟨by rw [stemEq, hy, hx], hx⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨rfl, hyn⟩ := List.append_inj h sameWidth
      obtain ⟨rfl, _⟩ := List.cons.inj hyn
      rw [q.undo_diagonal]

private theorem nonconstant_snoc_iff {xs : List α} {x : α} (member : x ∈ xs) :
    Nonconstant (xs ++ [x]) ↔ Nonconstant xs := by
  constructor
  · intro hn a eq
    have same : x = a := (List.mem_replicate.mp (eq ▸ member)).2
    exact hn a (by
      simp only [List.length_append, List.length_singleton, List.replicate_succ']
      rw [same]
      exact congrArg (· ++ [a]) eq)
  · intro hn a eq
    have eq' : xs ++ [x] = List.replicate xs.length a ++ [a] := by
      simpa only [List.length_append, List.length_singleton, List.replicate_succ'] using eq
    exact hn a (List.append_inj_left' eq' rfl)

private theorem coloring_stabilize (q : Quandle α) (w : BraidWord n) (s : Sign) :
    HasColoring q ⟨n, w⟩ ↔ HasColoring q ⟨n + 1, w.map Crossing.widen ++ [⟨Fin.last n, s⟩]⟩ := by
  constructor
  · rintro ⟨xs, length, fixed, nonconstant⟩
    change xs.length = n + 1 at length
    obtain ⟨stem, x, rfl, width⟩ := exists_last xs length
    have member : x ∈ stem ++ [x] := by simp
    refine ⟨(stem ++ [x]) ++ [x], by simp [width], ?_, (nonconstant_snoc_iff member).2 nonconstant⟩
    exact (fixed_stabilize q w s stem x x width).2 ⟨fixed, rfl⟩
  · rintro ⟨xs, length, fixed, nonconstant⟩
    change xs.length = (n + 1) + 1 at length
    obtain ⟨old, z, rfl, lengthOld⟩ := exists_last xs length
    obtain ⟨stem, x, rfl, width⟩ := exists_last old lengthOld
    obtain ⟨h, lastEq⟩ := (fixed_stabilize q w s stem x z width).1 fixed
    subst z
    have member : x ∈ stem ++ [x] := by simp
    exact ⟨stem ++ [x], lengthOld, h, (nonconstant_snoc_iff member).1 nonconstant⟩

private theorem coloring_markov_step (q : Quandle α) {a b : Braid} (step : MarkovStep a b) :
    HasColoring q a ↔ HasColoring q b := by
  cases step with
  | artin move =>
    unfold HasColoring
    refine exists_congr fun xs => and_congr_right fun width => ?_
    have eq := propagate_artin q move xs width
    change (_ = xs ∧ _) ↔ (_ = xs ∧ _)
    rw [eq]
  | cycle a b => exact ⟨coloring_cycle q a b, coloring_cycle q b a⟩
  | stabilize w s => exact coloring_stabilize q w s

theorem hasColoring_iff_of_markovEquivalent (q : Quandle α) {a b : Braid}
    (h : MarkovEquivalent a b) : HasColoring q a ↔ HasColoring q b := by
  induction h with
  | step move => exact coloring_markov_step q move
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem no_coloring_unknot (q : Quandle α) : ¬ HasColoring q unknot := by
  rintro ⟨xs, length, _, nonconstant⟩
  change xs.length = 1 at length
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp length
  exact nonconstant x rfl

/-- A nonconstant fixed quandle coloring certifies nontriviality in the
challenge's Markov model, for any braid word and strand count. -/
theorem not_isUnknot_of_coloring (q : Quandle α) {b : Braid} (h : HasColoring q b) :
    ¬ IsUnknot b :=
  fun unknotEq => no_coloring_unknot q ((hasColoring_iff_of_markovEquivalent q unknotEq).1 h)

/-- Check a proposed nonconstant coloring by evaluating just that assignment. -/
def checkColoring [DecidableEq α] (q : Quandle α) (b : Braid) : List α → Bool
  | [] => false
  | x :: tail => decide ((x :: tail).length = b.gaps + 1 ∧
      propagate q b.word (x :: tail) = x :: tail ∧
      x :: tail ≠ List.replicate (x :: tail).length x)

theorem checkColoring_sound [DecidableEq α] (q : Quandle α) (b : Braid) (xs : List α)
    (test : checkColoring q b xs = true) : HasColoring q b := by
  cases xs with
  | nil => cases test
  | cons x tail =>
    obtain ⟨width, fixed, different⟩ := of_decide_eq_true test
    refine ⟨x :: tail, width, fixed, ?_⟩
    intro a eq
    have same : x = a := (List.cons.inj
      (show x :: tail = a :: List.replicate tail.length a from eq)).1
    exact different (same.symm ▸ eq)

end Jones.BraidColoring
