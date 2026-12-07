import Proofs.KhovanovFilteredPairing
import Init.Data.List.MinMaxOn

/-! Search a finite coefficient matrix for a pivot of least quantum increase. -/

namespace Jones.Khovanov.Pivot

variable {α : Type} [DecidableEq α]

private def entryAtUsing (d : Complex α) (coeff : α → α → Bool)
    (correct : ∀ s t, coeff s t = d.d (basis s) t) (s t : α) : Option (Entry d) :=
  if distinct : s ≠ t then
    if nonzero : coeff s t = true then some ⟨s,t,distinct,(correct s t).symm.trans nonzero⟩ else none
  else none

private def entriesUsing (nodes : List α) (d : Complex α) (coeff : α → α → Bool)
    (correct : ∀ s t, coeff s t = d.d (basis s) t) : List (Entry d) :=
  nodes.flatMap fun s => nodes.filterMap (entryAtUsing d coeff correct s)

private def entries (nodes : List α) (d : Complex α) : List (Entry d) :=
  entriesUsing nodes d (fun s t => d.d (basis s) t) (fun _ _ => rfl)

/-- Scan both indices of the matrix and choose a nonzero entry of minimum quantum increase. -/
def minimumEntry (nodes : List α) (d : Complex α) (quantum : α → Int) : Option (Entry d) :=
  (entries nodes d).minOn? fun e => quantum e.target - quantum e.source

/-- Search for the same pivot using a supplied coefficient lookup. -/
def minimumEntryUsing (nodes : List α) (d : Complex α) (quantum : α → Int) (coeff : α → α → Bool)
    (correct : ∀ s t, coeff s t = d.d (basis s) t) : Option (Entry d) :=
  (entriesUsing nodes d coeff correct).minOn? fun e => quantum e.target - quantum e.source

theorem minimumEntryUsing_eq (nodes : List α) (d : Complex α) (quantum : α → Int) (coeff : α → α → Bool)
    (correct : ∀ s t, coeff s t = d.d (basis s) t) :
    minimumEntryUsing nodes d quantum coeff correct = minimumEntry nodes d quantum := by
  have same : coeff = fun s t => d.d (basis s) t := funext (fun s => funext (correct s))
  subst coeff
  rfl

private theorem entry_mem {nodes : List α} {d : Complex α} (complete : ∀ a, a ∈ nodes)
    {s t : α} (distinct : s ≠ t) (nonzero : d.d (basis s) t = true) :
    (⟨s,t,distinct,nonzero⟩ : Entry d) ∈ entries nodes d := by
  apply List.mem_flatMap.mpr
  refine ⟨s, complete s, List.mem_filterMap.mpr ⟨t, complete t, ?_⟩⟩
  simp [entryAtUsing, distinct, nonzero]

/-- Every nonzero entry is at least as large in quantum increase as the selected entry. -/
theorem minimumEntry_bound {nodes : List α} {d : Complex α} {quantum : α → Int}
    (complete : ∀ a, a ∈ nodes) {e : Entry d} (found : minimumEntry nodes d quantum = some e)
    (degree : α → Int) (adjacent : RaisesDegree degree d)
    {s t : α} (nonzero : d.d (basis s) t = true) : quantum e.target - quantum e.source ≤ quantum t - quantum s := by
  have different : s ≠ t := by
    intro same
    have h := degree_nonzero adjacent nonzero
    rw [same] at h
    omega
  have mem := entry_mem complete different nonzero
  unfold minimumEntry at found
  rw [← List.minOn_eq_of_minOn?_eq_some found]
  exact List.apply_minOn_le_of_mem (f := fun a : Entry d => quantum a.target - quantum a.source) mem

/-- An empty search means the whole differential vanishes. -/
theorem minimumEntry_none {nodes : List α} {d : Complex α} {quantum : α → Int}
    (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (degree : α → Int) (adjacent : RaisesDegree degree d)
    (missing : minimumEntry nodes d quantum = none) (v : Vector α) : d.d v = zero := by
  funext t
  rw [Reduction.FiniteComplex.differential_columns nodes nd complete]
  change _ = false
  rw [← Linearization.sum_false nodes]
  apply Linearization.sum_congr
  intro s _
  cases h : d.d (basis s) t
  · simp
  · have different : s ≠ t := by
      intro same
      have degree := degree_nonzero adjacent h
      rw [same] at degree
      omega
    have some := List.isSome_minOn?_of_mem
      (f := fun e : Entry d => quantum e.target - quantum e.source) (entry_mem complete different h)
    change (minimumEntry nodes d quantum).isSome = true at some
    rw [missing] at some
    contradiction

/-- A basis with at most one element has no distinct pivot indices. -/
theorem minimumEntry_none_of_short (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (size : nodes.length ≤ 1) (d : Complex α) (grade : α → Int) : minimumEntry nodes d grade = none := by
  cases found : minimumEntry nodes d grade with
  | none => rfl
  | some e =>
    have impossible := e.remaining_length nodes nd (complete e.source) (complete e.target)
    omega

end Jones.Khovanov.Pivot
