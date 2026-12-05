import Proofs.KhovanovPivotFiltration

/-!
# Transfer a filtered deformation through the ordinary pivots

Every ordinary pivot joins two generators of the same quantum degree.
It is a valid pivot for the deformation as well. The two rank-one
matrix updates continue to agree through quantum shift one.
-/

namespace Jones.Khovanov.Reduction

open Pivot

/-- A degree-one differential that agrees with the ordinary differential
up to strictly quantum-raising terms of shift at least two. -/
structure Deformation (c : FiniteComplex) where
  total : Complex c.Index
  columns : Matrix c.Index
  columns_correct : ∀ s t, readEntry columns s t = total.d (basis s) t
  homological : ∀ s t, total.d (basis s) t = true → (c.degree t).1 = (c.degree s).1 + 1
  leading : ∀ s t, (c.degree t).2 < (c.degree s).2 + 2 →
    total.d (basis s) t = c.coefficient s t

namespace Deformation

variable {c : FiniteComplex} (deformation : Deformation c)

def coefficient (s t : c.Index) : Bool := readEntry deformation.columns s t

theorem coefficient_eq (s t : c.Index) :
    deformation.coefficient s t = deformation.total.d (basis s) t :=
  deformation.columns_correct s t

private theorem ordinary_zero_below (s t : c.Index) (below : (c.degree t).2 < (c.degree s).2) :
    c.coefficient s t = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have same := congrArg Prod.snd (c.degree_of_nonzero h)
  change (c.degree t).2 = (c.degree s).2 at same
  omega

theorem zero_below (s t : c.Index) (below : (c.degree t).2 < (c.degree s).2) :
    deformation.total.d (basis s) t = false := by
  rw [deformation.leading s t (by omega), ordinary_zero_below s t below]

private theorem filtered {q : Int} {v : Vector c.Index}
    (hv : FilteredIn (fun s => (c.degree s).2) q v) :
    FilteredIn (fun s => (c.degree s).2) q (deformation.total.d v) := by
  have next := differential_filtered c.nodes c.nodup c.complete deformation.total
    (fun s => (c.degree s).2) 0 (fun s t nonzero => by
      by_cases h : (c.degree s).2 ≤ (c.degree t).2
      · simpa using h
      · have zero := deformation.zero_below s t (by omega)
        rw [zero] at nonzero
        contradiction) hv
  simpa using next

private theorem pivot_quantum (e : Entry c.differential) :
    (c.degree e.target).2 = (c.degree e.source).2 := by
  have h := congrArg Prod.snd (c.degree_of_nonzero ((c.coefficient_eq _ _).trans e.nonzero))
  exact h

private theorem pivot_homological (e : Entry c.differential) :
    (c.degree e.target).1 = (c.degree e.source).1 + 1 :=
  congrArg Prod.fst (c.degree_of_nonzero ((c.coefficient_eq _ _).trans e.nonzero))

/-- The deformation has the same nonzero coefficient at each ordinary pivot. -/
def liftPivot (e : Entry c.differential) : Entry deformation.total where
  source := e.source
  target := e.target
  distinct := e.distinct
  nonzero := by
    rw [deformation.leading _ _ (by have same := pivot_quantum e; omega), c.coefficient_eq]
    exact e.nonzero

private theorem cross_leading (e : Entry c.differential) (s t : c.Index)
    (near : (c.degree t).2 < (c.degree s).2 + 2) :
    (deformation.total.d (basis s) e.target && deformation.total.d (basis e.source) t) =
      (c.coefficient s e.target && c.coefficient e.source t) := by
  have same := pivot_quantum e
  by_cases incoming : (c.degree e.target).2 < (c.degree s).2 + 2
  · rw [deformation.leading s e.target incoming]
    by_cases outgoing : (c.degree t).2 < (c.degree e.source).2 + 2
    · rw [deformation.leading e.source t outgoing]
    · have h := ordinary_zero_below s e.target (by omega)
      simp [h]
  · have below : (c.degree t).2 < (c.degree e.source).2 := by omega
    rw [deformation.zero_below e.source t below, ordinary_zero_below e.source t below]
    simp

private def update (e : Entry c.differential) (s t : e.Surviving) : Bool :=
  deformation.coefficient s.val t.val ^^
    (deformation.coefficient s.val e.target && deformation.coefficient e.source t.val)

private theorem update_correct (e : Entry c.differential) (s t : e.Surviving) :
    deformation.update e s t = (deformation.liftPivot e).reduced.d (basis s) t := by
  unfold update
  simp only [deformation.coefficient_eq]
  exact ((deformation.liftPivot e).reduced_coefficient s t).symm

/-- Cancel the same pivot in both complexes. The filtration and its
leading differential are preserved by the two matrix updates. -/
def remove (e : Entry c.differential) : Deformation (c.remove e) where
  total := (deformation.liftPivot e).reduced
  columns := FiniteComplex.cache (c.remove e).nodes (deformation.update e)
  columns_correct := fun s t =>
    (FiniteComplex.cache_correct _ _ (c.remove e).complete s t).trans (deformation.update_correct e s t)
  homological := by
    intro s t h
    change (c.degree t.val).1 = (c.degree s.val).1 + 1
    have matrix := ((deformation.liftPivot e).reduced_coefficient s t).symm.trans h
    by_cases direct : deformation.total.d (basis s.val) t.val = true
    · exact deformation.homological s.val t.val direct
    · have absent : deformation.total.d (basis s.val) t.val = false := Bool.eq_false_iff.mpr direct
      rw [absent, Bool.false_xor, Bool.and_eq_true] at matrix
      have inDegree := deformation.homological s.val e.target matrix.1
      have outDegree := deformation.homological e.source t.val matrix.2
      have pivot := pivot_homological e
      omega
  leading := by
    intro s t near
    refine ((deformation.liftPivot e).reduced_coefficient s t).trans ?_
    change (deformation.total.d (basis s.val) t.val ^^
      (deformation.total.d (basis s.val) e.target && deformation.total.d (basis e.source) t.val)) =
        (c.remove e).coefficient s t
    rw [deformation.leading s.val t.val near, deformation.cross_leading e s.val t.val near]
    exact (c.remove_coefficient e s t).symm

/-- A comparison of the deformed homologies along an ordinary pivot path. -/
structure Transfer {c : FiniteComplex} (initial : Deformation c) (terminal : FiniteComplex) where
  result : Deformation terminal
  lift : result.total.Homology → initial.total.Homology
  lower : initial.total.Homology → result.total.Homology
  lift_lower : ∀ h, lift (lower h) = h
  lower_lift : ∀ h, lower (lift h) = h
  lift_filtered : ∀ {q h}, result.total.classFiltered (fun s => (terminal.degree s).2) q h →
    initial.total.classFiltered (fun s => (c.degree s).2) q (lift h)
  lower_filtered : ∀ {q h}, initial.total.classFiltered (fun s => (c.degree s).2) q h →
    result.total.classFiltered (fun s => (terminal.degree s).2) q (lower h)
  lower_homological : ∀ (weight : Int) {q h},
    initial.total.classFiltered (fun s => weight * (c.degree s).1) q h →
    result.total.classFiltered (fun s => weight * (terminal.degree s).1) q (lower h)
  lower_zero : lower initial.total.zeroClass = result.total.zeroClass

/-- Follow the original exact reducer's pivots on the filtered deformation. -/
def transfer {initial terminal : FiniteComplex} : (path : PivotPath initial terminal) →
    (deformation : Deformation initial) → Transfer deformation terminal
  | .refl _, deformation => ⟨deformation, id, id, fun _ => rfl, fun _ => rfl,
      fun h => h, fun h => h, fun _ {_ _} h => h, rfl⟩
  | .step e tail, deformation =>
    let pivot := deformation.liftPivot e
    let rest := transfer tail (deformation.remove e)
    { result := rest.result
      lift := fun x => pivot.onHomology (rest.lift x)
      lower := fun x => rest.lower (pivot.fromHomology x)
      lift_lower := fun x =>
        (congrArg pivot.onHomology (rest.lift_lower (pivot.fromHomology x))).trans
          (pivot.onHomology_fromHomology x)
      lower_lift := fun x =>
        (congrArg rest.lower (pivot.fromHomology_onHomology (rest.lift x))).trans (rest.lower_lift x)
      lift_filtered := fun h => pivot.onHomology_filtered (fun s => (initial.degree s).2) 0
        (by rw [Int.add_zero]; exact pivot_quantum e)
        (fun h => by simpa only [Int.add_zero] using deformation.filtered h) (rest.lift_filtered h)
      lower_filtered := fun h => rest.lower_filtered (pivot.fromHomology_filtered (fun s => (initial.degree s).2) 0
        (by rw [Int.add_zero]; exact pivot_quantum e)
        (fun h => by simpa only [Int.add_zero] using deformation.filtered h) h)
      lower_homological := fun weight {_ _} h => rest.lower_homological weight
        (pivot.fromHomology_homologicalFiltered (fun s => (initial.degree s).1)
          initial.nodes initial.nodup initial.complete deformation.homological weight h)
      lower_zero := (congrArg rest.lower pivot.fromHomology_zero).trans rest.lower_zero }
termination_by structural path => path

/-- Once the ordinary differential vanishes, every nonzero surviving
entry joins adjacent homological degrees and raises quantum degree by
at least two. -/
theorem rising_of_ordinary_zero (ordinaryZero : ∀ v, c.differential.d v = zero)
    {s t : c.Index} (nonzero : deformation.total.d (basis s) t = true) :
    (c.degree t).1 = (c.degree s).1 + 1 ∧ (c.degree s).2 + 2 ≤ (c.degree t).2 := by
  refine ⟨deformation.homological s t nonzero, ?_⟩
  by_cases near : (c.degree t).2 < (c.degree s).2 + 2
  · rw [deformation.leading s t near, c.coefficient_eq, ordinaryZero] at nonzero
    contradiction
  · omega

end Deformation
end Jones.Khovanov.Reduction
