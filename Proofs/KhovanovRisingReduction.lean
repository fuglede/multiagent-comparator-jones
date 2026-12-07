import Proofs.KhovanovDeformationTransfer
import Init.Data.List.MinMaxOn

/-!
# Minimum-gap cancellation for a quantum-raising differential

Cancel a nonzero entry of smallest quantum shift. In its rank-one
matrix update, each contributing entry shifts by at least the pivot
shift. The two entries less the pivot shift therefore still shift by
at least that amount.
-/

namespace Jones.Khovanov.Reduction

open Pivot

/-- A finite complex whose differential increases homological degree
by one and quantum degree by at least the specified positive shift. -/
structure RisingComplex where
  Index : Type
  indexDecEq : DecidableEq Index
  nodes : List Index
  complete : ∀ x, x ∈ nodes
  nodup : nodes.Nodup
  total : Complex Index
  degree : Index → Int × Int
  columns : Matrix Index
  columns_correct : ∀ s t, @readEntry Index indexDecEq columns s t = total.d (@basis Index indexDecEq s) t
  minimumShift : Int
  minimumShift_pos : 2 ≤ minimumShift
  rises : ∀ s t, total.d (@basis Index indexDecEq s) t = true →
    (degree t).1 = (degree s).1 + 1 ∧ minimumShift ≤ (degree t).2 - (degree s).2

/-- The two bidegrees removed by one minimum-gap cancellation. -/
structure RisingPair where
  source : Int × Int
  target : Int × Int
  homological : target.1 = source.1 + 1
  quantum : 2 ≤ target.2 - source.2

def RisingPair.degrees (p : RisingPair) : List (Int × Int) := [p.source, p.target]

def RisingPair.gap (p : RisingPair) : Int := p.target.2 - p.source.2

namespace RisingComplex

instance (c : RisingComplex) : DecidableEq c.Index := c.indexDecEq

variable (c : RisingComplex)

def degreeTable : List (Int × Int) := c.nodes.map c.degree

def coefficient (s t : c.Index) : Bool := readEntry c.columns s t

theorem coefficient_eq (s t : c.Index) : c.coefficient s t = c.total.d (basis s) t := c.columns_correct s t

private def entryOf (s t : c.Index) (h : c.coefficient s t = true) : Entry c.total where
  source := s
  target := t
  distinct := by
    intro eq
    have same := (c.rises s t ((c.coefficient_eq s t).symm.trans h)).1
    rw [eq] at same
    omega
  nonzero := (c.coefficient_eq s t).symm.trans h

private def entries : List (Entry c.total) :=
  c.nodes.flatMap fun s => c.nodes.filterMap fun t =>
    if h : c.coefficient s t = true then some (c.entryOf s t h) else none

private theorem mem_entries (e : Entry c.total) : e ∈ c.entries := by
  obtain ⟨s,t,ne,coeff⟩ := e
  have hit := (c.coefficient_eq s t).trans coeff
  apply List.mem_flatMap.mpr
  refine ⟨s, c.complete s, List.mem_filterMap.mpr ⟨t, c.complete t, ?_⟩⟩
  simp only [hit, dite_true]
  rfl

def gap (e : Entry c.total) : Int := (c.degree e.target).2 - (c.degree e.source).2

/-- Choose the first nonzero entry of least quantum shift. -/
def minimumPivot : Option (Entry c.total) := c.entries.minOn? c.gap

private theorem gap_le_of_minimum {e : Entry c.total} (minimal : c.minimumPivot = some e)
    (f : Entry c.total) : c.gap e ≤ c.gap f := by
  have bound := List.apply_minOn_le_of_mem (f := c.gap) (c.mem_entries f)
  rw [List.minOn_eq_of_minOn?_eq_some minimal] at bound
  exact bound

private theorem zero_of_no_pivot (noneFound : c.minimumPivot = none) (v : Vector c.Index) :
    c.total.d v = zero := by
  have columns (s t : c.Index) : c.total.d (basis s) t = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have existsEntry := List.isSome_minOn?_of_mem (f := c.gap)
      (c.mem_entries (c.entryOf s t ((c.coefficient_eq s t).trans h)))
    change (c.minimumPivot).isSome = true at existsEntry
    rw [noneFound] at existsEntry
    contradiction
  funext t
  simp [FiniteComplex.differential_columns c.nodes c.nodup c.complete c.total v t, columns, zero]

private def update (e : Entry c.total) (s t : e.Surviving) : Bool :=
  c.coefficient s.val t.val ^^ (c.coefficient s.val e.target && c.coefficient e.source t.val)

private theorem update_eq (e : Entry c.total) (s t : e.Surviving) :
    c.update e s t = e.reduced.d (basis s) t := by
  simp only [update, c.coefficient_eq, e.reduced_coefficient]

private theorem gap_nonzero {e : Entry c.total} (minimal : c.minimumPivot = some e)
    (s t : c.Index) (nonzero : c.total.d (basis s) t = true) :
    c.gap e ≤ (c.degree t).2 - (c.degree s).2 :=
  c.gap_le_of_minimum minimal (c.entryOf s t ((c.coefficient_eq s t).trans nonzero))

private theorem filtered_at_minimum {e : Entry c.total} (minimal : c.minimumPivot = some e)
    {q : Int} {v : Vector c.Index} (hv : FilteredIn (fun s => (c.degree s).2) q v) :
    FilteredIn (fun s => (c.degree s).2) (q+c.gap e) (c.total.d v) :=
  differential_filtered c.nodes c.nodup c.complete c.total (fun s => (c.degree s).2) (c.gap e)
    (fun s t nonzero => by have h := c.gap_nonzero minimal s t nonzero; omega) hv

private theorem gap_at_pivot (e : Entry c.total) : (c.degree e.target).2 = (c.degree e.source).2 + c.gap e := by
  unfold gap
  omega

/-- Cancel a minimum-gap pivot. The new lower bound on quantum shift
is the gap of the canceled pivot. -/
def remove (e : Entry c.total) (minimal : c.minimumPivot = some e) : RisingComplex where
  Index := e.Surviving
  indexDecEq := inferInstance
  nodes := e.remaining c.nodes
  complete := fun s => (e.mem_remaining c.nodes s).mpr (c.complete s.val)
  nodup := e.remaining_nodup c.nodes c.nodup
  total := e.reduced
  degree := fun s => c.degree s.val
  columns := FiniteComplex.cache (e.remaining c.nodes) (c.update e)
  columns_correct := fun s t =>
    (FiniteComplex.cache_correct _ _ (fun x => (e.mem_remaining c.nodes x).mpr (c.complete x.val)) s t).trans
      (c.update_eq e s t)
  minimumShift := c.gap e
  minimumShift_pos := Int.le_trans c.minimumShift_pos (c.rises e.source e.target e.nonzero).2
  rises := by
    intro s t h
    change (c.degree t.val).1 = (c.degree s.val).1 + 1 ∧
      c.gap e ≤ (c.degree t.val).2 - (c.degree s.val).2
    rw [e.reduced_coefficient] at h
    by_cases direct : c.total.d (basis s.val) t.val = true
    · exact ⟨(c.rises s.val t.val direct).1, c.gap_nonzero minimal s.val t.val direct⟩
    · have hzero := Bool.eq_false_iff.mpr direct
      rw [hzero, Bool.false_xor, Bool.and_eq_true] at h
      have incoming := c.gap_nonzero minimal s.val e.target h.1
      have outgoing := c.gap_nonzero minimal e.source t.val h.2
      have p := (c.rises e.source e.target e.nonzero).1
      have sToB := (c.rises s.val e.target h.1).1
      have aToT := (c.rises e.source t.val h.2).1
      unfold gap at *
      exact ⟨by omega, by omega⟩

private def pairOf (e : Entry c.total) : RisingPair :=
  ⟨c.degree e.source, c.degree e.target, (c.rises e.source e.target e.nonzero).1,
    Int.le_trans c.minimumShift_pos (c.rises e.source e.target e.nonzero).2⟩

private theorem remove_perm (e : Entry c.total) (minimal : c.minimumPivot = some e) :
    c.degreeTable.Perm ((c.pairOf e).degrees ++ (c.remove e minimal).degreeTable) := by
  have perm := (e.remaining_perm c.nodes c.nodup (c.complete e.source) (c.complete e.target)).map c.degree
  change (c.nodes.map c.degree).Perm
    (c.degree e.source :: c.degree e.target :: (e.remaining c.nodes).map (fun a => c.degree a.val))
  simpa only [List.map_cons, List.map_map, Function.comp_def] using perm

/-- All the recorded pairs come from a sequence of minimum-gap pivots.
The remaining complex has zero differential and the original homology. -/
structure NormalForm (input : RisingComplex) where
  terminal : RisingComplex
  zeroDifferential : ∀ v, terminal.total.d v = zero
  pairs : List RisingPair
  degrees : input.degreeTable.Perm (pairs.flatMap RisingPair.degrees ++ terminal.degreeTable)
  ordered : pairs.Pairwise (fun a b => a.gap ≤ b.gap)
  lowerBound : ∀ p ∈ pairs, input.minimumShift ≤ p.gap
  lift : terminal.total.Homology → input.total.Homology
  lower : input.total.Homology → terminal.total.Homology
  lift_lower : ∀ h, lift (lower h) = h
  lower_lift : ∀ h, lower (lift h) = h
  lift_filtered : ∀ {q h}, terminal.total.classFiltered (fun s => (terminal.degree s).2) q h →
    input.total.classFiltered (fun s => (input.degree s).2) q (lift h)
  lower_filtered : ∀ {q h}, input.total.classFiltered (fun s => (input.degree s).2) q h →
    terminal.total.classFiltered (fun s => (terminal.degree s).2) q (lower h)
  lower_homological : ∀ (weight : Int) {q h},
    input.total.classFiltered (fun s => weight * (input.degree s).1) q h →
    terminal.total.classFiltered (fun s => weight * (terminal.degree s).1) q (lower h)
  lower_zero : lower input.total.zeroClass = terminal.total.zeroClass

private def reduceWithin (fuel : Nat) (c : RisingComplex) (bound : c.nodes.length ≤ fuel) : NormalForm c :=
  match h : c.minimumPivot with
  | none =>
    { terminal := c
      zeroDifferential := c.zero_of_no_pivot h
      pairs := []
      degrees := .refl _
      ordered := .nil
      lowerBound := fun _ h => (List.not_mem_nil h).elim
      lift := id
      lower := id
      lift_lower := fun _ => rfl
      lower_lift := fun _ => rfl
      lift_filtered := fun h => h
      lower_filtered := fun h => h
      lower_homological := fun _ {_ _} h => h
      lower_zero := rfl }
  | some e =>
    have smaller : (c.remove e h).nodes.length + 2 = c.nodes.length :=
      e.remaining_length c.nodes c.nodup (c.complete e.source) (c.complete e.target)
    match fuel with
    | 0 => False.elim (by omega)
    | k + 1 =>
      let step := c.pairOf e
      let rest := reduceWithin k (c.remove e h) (by omega)
      { terminal := rest.terminal
        zeroDifferential := rest.zeroDifferential
        pairs := step :: rest.pairs
        degrees := by
          simpa only [List.flatMap_cons, List.append_assoc] using
            (c.remove_perm e h).trans (rest.degrees.append_left step.degrees)
        ordered := .cons (fun p hp => rest.lowerBound p hp) rest.ordered
        lowerBound := by
          intro p hp
          have lower := (c.rises e.source e.target e.nonzero).2
          rcases List.mem_cons.mp hp with rfl | hp
          · exact lower
          · exact Int.le_trans lower (rest.lowerBound p hp)
        lift := fun x => e.onHomology (rest.lift x)
        lower := fun h => rest.lower (e.fromHomology h)
        lift_lower := fun h => (congrArg e.onHomology (rest.lift_lower (e.fromHomology h))).trans
          (e.onHomology_fromHomology h)
        lower_lift := fun h => (congrArg rest.lower (e.fromHomology_onHomology (rest.lift h))).trans
          (rest.lower_lift h)
        lift_filtered := fun support => e.onHomology_filtered (fun s => (c.degree s).2) (c.gap e)
          (c.gap_at_pivot e) (fun support => c.filtered_at_minimum h support) (rest.lift_filtered support)
        lower_filtered := fun support => rest.lower_filtered
          (e.fromHomology_filtered (fun s => (c.degree s).2) (c.gap e)
            (c.gap_at_pivot e) (fun support => c.filtered_at_minimum h support) support)
        lower_homological := fun weight {_ _} support => rest.lower_homological weight
          (e.fromHomology_homologicalFiltered (fun s => (c.degree s).1) c.nodes c.nodup c.complete
            (fun s t nonzero => (c.rises s t nonzero).1) weight support)
        lower_zero := (congrArg rest.lower e.fromHomology_zero).trans rest.lower_zero }
termination_by structural fuel

def reduce (c : RisingComplex) : NormalForm c := reduceWithin c.nodes.length c (Nat.le_refl _)

end RisingComplex
end Jones.Khovanov.Reduction
