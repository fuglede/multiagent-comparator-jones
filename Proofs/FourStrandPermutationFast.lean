import Proofs.ClosurePermutation

/-! A four-column closure test from the orbit of column zero. -/

namespace Jones.ClosurePermutation

private theorem not_singleCycle_of_invariant (w : List (Fin 3)) (p : Nat → Prop)
    (step : ∀ a, p (follow w a) ↔ p a) (start : p 0) (missing : ∃ a : Fin 4, ¬p a.val) :
    cycleCount w ≠ 1 := by
  intro one
  obtain ⟨a, avoid⟩ := missing
  exact avoid (((cycleCount_one_iff w).mp one 0 a).invariant step |>.mp start)

private inductive Column where
  | first | second | third | fourth
  deriving DecidableEq

private def Column.number : Column → Nat
  | .first => 0
  | .second => 1
  | .third => 2
  | .fourth => 3

private def swapColumn (c : Column) (gap : Fin 3) : Column :=
  match c with
  | .first => if gap = 0 then .second else .first
  | .second => if gap = 0 then .first else if gap = 1 then .third else .second
  | .third => if gap = 1 then .second else if gap = 2 then .fourth else .third
  | .fourth => if gap = 2 then .third else .fourth

private theorem swapColumn_number (c : Column) (i : Fin 3) :
    (swapColumn c i).number = swap i.val c.number := by
  have casesIndex : i = 0 ∨ i = 1 ∨ i = 2 := by
    have size := i.isLt
    simp only [← Fin.val_inj]
    omega
  rcases casesIndex with rfl | rfl | rfl <;> cases c <;> decide +kernel

private theorem followColumn_number (w : List (Fin 3)) (c : Column) :
    (w.foldl swapColumn c).number = follow w c.number := by
  induction w generalizing c with
  | nil => rfl
  | cons i w ih =>
    change (w.foldl swapColumn (swapColumn c i)).number = follow w (swap i.val c.number)
    rw [ih,swapColumn_number]

/-- A single four-cycle cannot revisit column zero in its first three steps. -/
def fourCycleTest (w : List (Fin 3)) : Bool :=
  let step := w.foldl swapColumn
  let a := step .first
  let b := step a
  let c := step b
  a.number != 0 && b.number != 0 && c.number != 0

theorem fourCycleTest_of_cycleCount_one (w : List (Fin 3)) (one : cycleCount w = 1) :
    fourCycleTest w = true := by
  let f := follow w
  let a := f 0
  let b := f a
  let c := f b
  have inj : Function.Injective f := by
    intro x y same
    have inverse := congrArg (follow w.reverse) same
    simpa only [f, follow_reverse] using inverse
  have first : a ≠ 0 := by
    intro fixed
    apply not_singleCycle_of_invariant w (· = 0) _ rfl ⟨1,by decide⟩ one
    intro x
    change f x = 0 ↔ x = 0
    exact ⟨fun h => inj (h.trans fixed.symm), fun h => (congrArg f h).trans fixed⟩
  have second : b ≠ 0 := by
    intro loop
    have firstStep : f 0 = a := rfl
    have secondStep : f a = 0 := loop
    have missing : ∃ x : Fin 4, ¬ (x.val = 0 ∨ x.val = a) := by
      by_cases h : a = 1
      · exact ⟨2,by change ¬ (2 = 0 ∨ 2 = a); omega⟩
      · exact ⟨1,by change ¬ (1 = 0 ∨ 1 = a); omega⟩
    refine not_singleCycle_of_invariant w (fun x => x = 0 ∨ x = a) ?_ (.inl rfl) missing one
    intro x
    change (f x = 0 ∨ f x = a) ↔ (x = 0 ∨ x = a)
    constructor
    · rintro (zero | middle)
      · exact .inr (inj (zero.trans secondStep.symm))
      · exact .inl (inj (middle.trans firstStep.symm))
    · rintro (rfl | rfl)
      · exact .inr firstStep
      · exact .inl secondStep
  have third : c ≠ 0 := by
    intro loop
    have firstStep : f 0 = a := rfl
    have secondStep : f a = b := rfl
    have thirdStep : f b = 0 := loop
    have missing : ∃ x : Fin 4, ¬ (x.val = 0 ∨ x.val = a ∨ x.val = b) := by
      by_cases h₁ : 1 ≠ a ∧ 1 ≠ b
      · exact ⟨1,by change ¬ (1 = 0 ∨ 1 = a ∨ 1 = b); omega⟩
      by_cases h₂ : 2 ≠ a ∧ 2 ≠ b
      · exact ⟨2,by change ¬ (2 = 0 ∨ 2 = a ∨ 2 = b); omega⟩
      exact ⟨3,by change ¬ (3 = 0 ∨ 3 = a ∨ 3 = b); omega⟩
    refine not_singleCycle_of_invariant w (fun x => x = 0 ∨ x = a ∨ x = b) ?_ (.inl rfl) missing one
    intro x
    change (f x = 0 ∨ f x = a ∨ f x = b) ↔ (x = 0 ∨ x = a ∨ x = b)
    constructor
    · rintro (zero | middle | last)
      · exact .inr (.inr (inj (zero.trans thirdStep.symm)))
      · exact .inl (inj (middle.trans firstStep.symm))
      · exact .inr (.inl (inj (last.trans secondStep.symm)))
    · rintro (rfl | rfl | rfl)
      · exact .inr (.inl firstStep)
      · exact .inr (.inr secondStep)
      · exact .inl thirdStep
  have zero : Column.first.number = 0 := rfl
  simpa only [fourCycleTest,followColumn_number,zero,Bool.and_eq_true,bne_iff_ne] using
    (show (a ≠ 0 ∧ b ≠ 0) ∧ c ≠ 0 from ⟨⟨first,second⟩,third⟩)

end Jones.ClosurePermutation
