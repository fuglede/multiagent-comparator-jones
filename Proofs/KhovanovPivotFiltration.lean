import Proofs.KhovanovReduction

/-!
# Filtration of a pivot comparison

If the differential raises quantum degree by at least the quantum
shift of a pivot, its two comparison maps preserve the decreasing
filtration. The contracting homotopy lowers that filtration by the
pivot shift.
-/

namespace Jones.Khovanov.Pivot

/-- Cochains supported in quantum degree at least the given cutoff. -/
def FilteredIn (degree : α → Int) (q : Int) (v : Vector α) : Prop :=
  ∀ s, degree s < q → v s = false

theorem FilteredIn.add {degree : α → Int} {q : Int} {v w : Vector α}
    (hv : FilteredIn degree q v) (hw : FilteredIn degree q w) : FilteredIn degree q (add v w) := by
  intro s below
  simp [Pivot.add, hv s below, hw s below]

theorem differential_filtered [DecidableEq α] (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ s, s ∈ nodes) (d : Complex α) (degree : α → Int) (shift : Int)
    (rises : ∀ s t, d.d (basis s) t = true → degree s + shift ≤ degree t)
    {q : Int} {v : Vector α} (hv : FilteredIn degree q v) : FilteredIn degree (q+shift) (d.d v) := by
  intro t below
  rw [Reduction.FiniteComplex.differential_from_basis nodes nd complete d v t]
  rw [Linearization.sum_congr (g := fun _ => false), Linearization.sum_false]
  intro s _
  by_cases hs : degree s < q
  · simp [hv s hs]
  · have coefficient : d.d (basis s) t = false := Bool.eq_false_iff.mpr (fun h => by
      have order := rises s t h
      omega)
    simp [coefficient]

/-- A homology class admits a cycle at or above the specified cutoff. -/
def Complex.classFiltered (d : Complex α) (degree : α → Int) (q : Int) (h : d.Homology) : Prop :=
  ∃ x : d.Cycle, Quotient.mk _ x = h ∧ FilteredIn degree q x.val

def Complex.zeroClass (d : Complex α) : d.Homology := Quotient.mk _ ⟨zero, d.map_zero⟩

namespace Entry

variable [DecidableEq α] {d : Complex α} (e : Entry d) (degree : α → Int)

private theorem h_filtered (shift : Int) (atPivot : degree e.target = degree e.source + shift)
    {q : Int} {v : Vector α} (hv : FilteredIn degree q v) :
    FilteredIn degree (q-shift) (e.h v) := by
  intro s below
  by_cases hs : s = e.source
  · subst s
    have targetBelow : degree e.target < q := by omega
    simp [h, scale, hv _ targetBelow]
  · simp [h, scale, basis, Ne.symm hs]

private theorem project_filtered (shift : Int) (atPivot : degree e.target = degree e.source + shift)
    (raises : ∀ {q v}, FilteredIn degree q v → FilteredIn degree (q+shift) (d.d v))
    {q : Int} {v : Vector α} (hv : FilteredIn degree q v) : FilteredIn degree q (e.project v) := by
  have forward := raises (e.h_filtered degree shift atPivot hv)
  have backward := e.h_filtered degree shift atPivot (raises hv)
  have same1 : q-shift+shift = q := by omega
  have same2 : q+shift-shift = q := by omega
  rw [same1] at forward
  rw [same2] at backward
  exact (hv.add forward).add backward

theorem onHomology_filtered (shift : Int) (atPivot : degree e.target = degree e.source + shift)
    (raises : ∀ {q v}, FilteredIn degree q v → FilteredIn degree (q+shift) (d.d v))
    {q : Int} {x : e.reduced.Homology} (hx : e.reduced.classFiltered (fun s => degree s.val) q x) :
    d.classFiltered degree q (e.onHomology x) := by
  obtain ⟨v, rfl, hv⟩ := hx
  have liftSupported : FilteredIn degree q (e.extend v.val) := by
    intro s below
    unfold extend
    split
    · exact hv _ below
    · rfl
  exact ⟨⟨e.inclusion v.val, by rw [← e.include_chain, v.property, e.inclusion_zero]⟩,
    rfl, e.project_filtered degree shift atPivot raises liftSupported⟩

theorem fromHomology_filtered (shift : Int) (atPivot : degree e.target = degree e.source + shift)
    (raises : ∀ {q v}, FilteredIn degree q v → FilteredIn degree (q+shift) (d.d v))
    {q : Int} {x : d.Homology} (hx : d.classFiltered degree q x) :
    e.reduced.classFiltered (fun s => degree s.val) q (e.fromHomology x) := by
  obtain ⟨v, rfl, hv⟩ := hx
  exact ⟨⟨e.retract v.val, by rw [← e.retract_chain, v.property, e.retract_zero]⟩,
    rfl, fun s below => e.project_filtered degree shift atPivot raises hv s.val below⟩

/-- A degree-one differential preserves both homological filtrations
through its pivot comparison. The weight may be negative. -/
theorem fromHomology_homologicalFiltered (nodes : List α) (nd : nodes.Nodup)
    (complete : ∀ s, s ∈ nodes)
    (degreeOne : ∀ s t, d.d (basis s) t = true → degree t = degree s + 1)
    (weight : Int) {q : Int} {x : d.Homology}
    (hx : d.classFiltered (fun s => weight * degree s) q x) :
    e.reduced.classFiltered (fun s => weight * degree s.val) q (e.fromHomology x) := by
  have rise (s t) (h : d.d (basis s) t = true) :
      weight * degree t = weight * degree s + weight := by
    rw [degreeOne s t h, Int.mul_add, Int.mul_one]
  exact e.fromHomology_filtered (fun s => weight * degree s) weight (rise _ _ e.nonzero)
    (fun h => differential_filtered nodes nd complete d _ weight
      (fun s t nonzero => by simpa only [rise s t nonzero] using Int.le_refl _) h) hx

@[simp] theorem fromHomology_zero : e.fromHomology d.zeroClass = e.reduced.zeroClass := by
  change Quotient.mk e.reduced.homologySetoid ⟨e.retract zero, _⟩ =
    Quotient.mk e.reduced.homologySetoid ⟨zero, _⟩
  congr 1
  exact Subtype.ext e.retract_zero

end Entry
end Jones.Khovanov.Pivot
