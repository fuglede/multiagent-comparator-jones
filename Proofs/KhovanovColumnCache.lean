import Proofs.KhovanovPageNormalForm

/-! Cache the columns of a differential while keeping their equality to
the certified complex. -/

namespace Jones.Khovanov.Pivot

open Reduction FiniteComplex

variable {α : Type} [DecidableEq α]

structure ColumnCache (nodes : List α) (d : Complex α) where
  columns : Matrix α
  correct : ∀ s t, readEntry columns s t = d.d (basis s) t

namespace ColumnCache

variable {nodes : List α} {d : Complex α}

def ofCoefficients (complete : ∀ s, s ∈ nodes) (f : α → α → Bool)
    (correct : ∀ s t, f s t = d.d (basis s) t) : ColumnCache nodes d :=
  ⟨cache nodes f, fun s t => (cache_correct nodes f complete s t).trans (correct s t)⟩

def coefficient (cached : ColumnCache nodes d) (s t : α) : Bool :=
  readEntry cached.columns s t

theorem coefficient_eq (cached : ColumnCache nodes d) (s t : α) :
    cached.coefficient s t = d.d (basis s) t := cached.correct s t

/-- Update cached entries by the binary Schur formula. The original
differential is used only in the proof. -/
def cancel (cached : ColumnCache nodes d) (complete : ∀ s, s ∈ nodes) (e : Entry d) :
    ColumnCache (e.remaining nodes) e.reduced :=
  ofCoefficients (fun s => (e.mem_remaining nodes s).mpr (complete s.val))
    (fun s t => cached.coefficient s.val t.val ^^
      (cached.coefficient s.val e.target && cached.coefficient e.source t.val))
    (fun s t => by rw [e.reduced_basis_entry, cached.coefficient_eq, cached.coefficient_eq, cached.coefficient_eq])

end ColumnCache

/-- Compute the page table with cached coefficient lookups and cached
updates at both the ordinary-basis and the page cancellation stages. -/
def cachedPageDegreeTable (fuel : Nat) {β : Type} [DecidableEq β] (nodes : List β)
    (complete : ∀ s, s ∈ nodes) (d : Complex β) (cached : ColumnCache nodes d)
    (degree : β → Int × Int) (cutoff : Int) : BigradedBasis :=
  match fuel with
  | 0 => nodes.map degree
  | k+1 =>
    match minimumEntryUsing nodes d (fun s => (degree s).2) cached.coefficient cached.coefficient_eq with
    | none => nodes.map degree
    | some e =>
      if (degree e.target).2 - (degree e.source).2 < cutoff then
        cachedPageDegreeTable k (e.remaining nodes) (fun s => (e.mem_remaining nodes s).mpr (complete s.val))
          e.reduced (cached.cancel complete e) (fun s => degree s.val) cutoff
      else nodes.map degree
termination_by structural fuel

/-- The cached evaluator preserves the original pivot order and returns
the same table, including ties in the minimum search. -/
theorem cachedPageDegreeTable_eq (fuel : Nat) :
    ∀ {β : Type} [DecidableEq β] (nodes : List β) (complete : ∀ s, s ∈ nodes)
      (d : Complex β) (cached : ColumnCache nodes d) (degree : β → Int × Int) (cutoff : Int),
      cachedPageDegreeTable fuel nodes complete d cached degree cutoff = pageDegreeTable fuel nodes d degree cutoff := by
  induction fuel with
  | zero => intros; rfl
  | succ k ih =>
    intro β _ nodes complete d cached degree cutoff
    rw [cachedPageDegreeTable, minimumEntryUsing_eq, pageDegreeTable]
    cases minimumEntry nodes d (fun a => (degree a).2) with
    | none => rfl
    | some e =>
      by_cases early : (degree e.target).2 - (degree e.source).2 < cutoff
      · simp only [ite_eq_left early]
        exact ih _ _ _ _ _ _
      · simp only [ite_eq_right early]

end Jones.Khovanov.Pivot
