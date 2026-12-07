import Proofs.BraidColoring

/-!
# Permutation coloring certificates at arbitrary degree

Permutation conjugation gives a coloring quandle. The certificate format
supplies the images and inverse images of each color as finite tables.
-/

namespace Jones.BraidColoring

structure Permutation (m : Nat) where
  apply : Fin m → Fin m
  unapply : Fin m → Fin m
  unapply_apply : ∀ i, unapply (apply i) = i
  apply_unapply : ∀ i, apply (unapply i) = i

namespace Permutation

@[ext] theorem ext {p q : Permutation m} (same : ∀ i, p.apply i = q.apply i) : p = q := by
  have forward : p.apply = q.apply := funext same
  have backward : p.unapply = q.unapply := by
    funext i
    have preimage : p.apply (q.unapply i) = i := (same _).trans (q.apply_unapply i)
    exact (congrArg p.unapply preimage).symm.trans (p.unapply_apply _)
  cases p
  cases q
  cases forward
  cases backward
  rfl

instance : DecidableEq (Permutation m) := fun p q =>
  if h : ∀ i, p.apply i = q.apply i then isTrue (ext h)
  else isFalse (fun eq => h fun i => congrArg (fun r : Permutation m => r.apply i) eq)

/-- Conjugate using the inverse of the right-hand permutation. -/
def over (p q : Permutation m) : Permutation m where
  apply i := q.unapply (p.apply (q.apply i))
  unapply i := q.unapply (p.unapply (q.apply i))
  unapply_apply i := by simp only [q.apply_unapply, p.unapply_apply, q.unapply_apply]
  apply_unapply i := by simp only [q.apply_unapply, p.apply_unapply, q.unapply_apply]

/-- Conjugate using the right-hand permutation. -/
def undo (p q : Permutation m) : Permutation m where
  apply i := q.apply (p.apply (q.unapply i))
  unapply i := q.apply (p.unapply (q.unapply i))
  unapply_apply i := by simp only [q.unapply_apply, p.unapply_apply, q.apply_unapply]
  apply_unapply i := by simp only [q.unapply_apply, p.apply_unapply, q.apply_unapply]

/-- The permutation coloring quandle works at every finite degree. -/
def quandle (m : Nat) : Quandle (Permutation m) where
  over := over
  undo := undo
  undo_over p q := ext (fun i => by simp only [undo, over, q.apply_unapply])
  over_undo p q := ext (fun i => by simp only [undo, over, q.unapply_apply])
  diagonal p := ext (fun i => by simp only [over, p.unapply_apply])
  distribute p q r := ext (fun i => by simp only [over, r.apply_unapply])

private theorem undo_relabel (p q g : Permutation m) :
    (p.undo q).over g = (p.over g).undo (q.over g) :=
  ext (fun i => by simp only [over, undo, g.apply_unapply])

private theorem propagate_singleton_relabel (g : Permutation m) (c : Crossing n)
    (xs : List (Permutation m)) (width : xs.length = n + 1) :
    (propagate (quandle m) [c] xs).map (·.over g) =
      propagate (quandle m) [c] (xs.map (·.over g)) := by
  let j := c.index.val
  have room := c.index.isLt
  have left : j < xs.length := by dsimp [j]; omega
  have right : j + 1 < xs.length := by dsimp [j]; omega
  let front := xs.take j
  let back := xs.drop (j+2)
  let x := xs[j]
  let y := xs[j+1]
  have form : xs = front ++ x :: y :: back := by
    have split := List.take_append_drop j xs
    rw [List.drop_eq_getElem_cons left, List.drop_eq_getElem_cons right] at split
    exact split.symm
  have gap : front.length = c.index.val := List.length_take_of_le (Nat.le_of_lt left)
  have mapGap : (front.map (·.over g)).length = c.index.val := by simpa using gap
  rw [form]
  simp only [List.map_append, List.map_cons]
  rw [propagate_singleton_at _ c _ _ _ _ gap, propagate_singleton_at _ c _ _ _ _ mapGap]
  simp only [List.map_append, List.map_cons]
  cases c.sign
  · exact congrArg (fun z => front.map (·.over g) ++ y.over g :: z :: back.map (·.over g))
      ((quandle m).distribute x y g)
  · exact congrArg (fun z => front.map (·.over g) ++ z :: x.over g :: back.map (·.over g))
      (undo_relabel y x g)

/-- Simultaneous conjugation commutes with color transport through a braid. -/
theorem propagate_relabel (g : Permutation m) (w : BraidWord n) (xs : List (Permutation m))
    (width : xs.length = n + 1) :
    (propagate (quandle m) w xs).map (·.over g) =
      propagate (quandle m) w (xs.map (·.over g)) := by
  induction w generalizing xs with
  | nil => rfl
  | cons c w ih =>
    rw [show c::w = [c] ++ w from rfl, propagate_append, propagate_append,
      ih _ (by simpa only [length_propagate] using width), propagate_singleton_relabel g c xs width]

/-- Simultaneous conjugation preserves a nonconstant fixed coloring. -/
theorem relabel_coloring (g : Permutation m) {b : Braid} {xs : List (Permutation m)}
    (width : xs.length = b.gaps + 1) (fixed : propagate (quandle m) b.word xs = xs)
    (nonconstant : Nonconstant xs) :
    (xs.map (·.over g)).length = b.gaps + 1 ∧
      propagate (quandle m) b.word (xs.map (·.over g)) = xs.map (·.over g) ∧
      Nonconstant (xs.map (·.over g)) := by
  refine ⟨by simpa using width, ?_, ?_⟩
  · rw [← propagate_relabel g b.word xs width, fixed]
  · intro p all
    apply nonconstant (p.undo g)
    have recovered := congrArg (List.map (·.undo g)) all
    have collapse (x : Permutation m) : (x.over g).undo g = x := (quandle m).undo_over x g
    simpa only [List.map_map, List.map_replicate, List.length_map, Function.comp_def,
      collapse, List.map_id'] using recovered

/-- The permutation and inverse image tables of a color. -/
structure Tables (m : Nat) where
  images : Vector (Fin m) m
  inverseImages : Vector (Fin m) m

/-- Validate both inverse identities before using a pair of finite tables. -/
def ofTables (tables : Tables m) : Option (Permutation m) :=
  if h : ∀ i, tables.inverseImages.get (tables.images.get i) = i ∧
      tables.images.get (tables.inverseImages.get i) = i then
    some ⟨tables.images.get, tables.inverseImages.get, fun i => (h i).1, fun i => (h i).2⟩
  else none

/-- Encode a permutation as a certificate color. -/
def toTables (p : Permutation m) : Tables m :=
  ⟨Vector.ofFn p.apply, Vector.ofFn p.unapply⟩

@[simp] theorem ofTables_toTables (p : Permutation m) : ofTables p.toTables = some p := by
  have forward (i : Fin m) : p.toTables.images.get i = p.apply i :=
    Vector.getElem_ofFn ..
  have backward (i : Fin m) : p.toTables.inverseImages.get i = p.unapply i :=
    Vector.getElem_ofFn ..
  have inverses (i : Fin m) : p.toTables.inverseImages.get (p.toTables.images.get i) = i ∧
      p.toTables.images.get (p.toTables.inverseImages.get i) = i := by
    simp only [forward, backward, p.unapply_apply, p.apply_unapply, and_self]
  unfold ofTables
  rw [dite_eq_left inverses, Option.some.injEq]
  exact ext forward

/-- Verify a nonconstant fixed permutation coloring given by image tables. -/
def check (b : Braid) (tables : List (Tables m)) : Bool :=
  match tables.mapM ofTables with
  | none => false
  | some colors => checkColoring (quandle m) b colors

/-- Accepted tables describe a nonconstant fixed coloring. -/
theorem check_sound {b : Braid} {tables : List (Tables m)}
    (accepted : check b tables = true) : HasColoring (quandle m) b := by
  unfold check at accepted
  cases decoded : tables.mapM ofTables with
  | none => simp [decoded] at accepted
  | some colors =>
    rw [decoded] at accepted
    exact checkColoring_sound _ _ _ accepted

/-- Every fixed permutation coloring with at least two colors is encodable. -/
theorem check_complete {b : Braid} (coloring : HasColoring (quandle m) b) :
    ∃ tables : List (Tables m), check b tables = true := by
  obtain ⟨colors, width, fixed, nonconstant⟩ := coloring
  have decode (xs : List (Permutation m)) : (xs.map toTables).mapM ofTables = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  refine ⟨colors.map toTables, ?_⟩
  rw [check, decode]
  cases colors with
  | nil => simp at width
  | cons x xs => exact decide_eq_true ⟨width, fixed, nonconstant x⟩

theorem not_isUnknot_of_check {b : Braid} {tables : List (Tables m)}
    (accepted : check b tables = true) : ¬ IsUnknot b :=
  not_isUnknot_of_coloring (quandle m) (check_sound accepted)

theorem counterexample_of_check {b : Braid} {tables : List (Tables m)}
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (accepted : check b tables = true) :
    ∃ b : Braid, IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b :=
  ⟨b, knot, unit, not_isUnknot_of_check accepted⟩

end Permutation
end Jones.BraidColoring
