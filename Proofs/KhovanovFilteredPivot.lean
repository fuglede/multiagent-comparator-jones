import Proofs.KhovanovPivot

/-! A pivot within one filtration degree preserves agreement on the first two layers. -/

namespace Jones.Khovanov.Pivot

variable {α : Type}

/-- Cochains supported at levels at least `q`. -/
def Above (grade : α → Int) (q : Int) (v : Vector α) : Prop :=
  ∀ a, grade a < q → v a = false

/-- The subspaces of the filtration are preserved by the differential. -/
abbrev Preserves (grade : α → Int) (d : Complex α) : Prop :=
  ∀ {q v}, Above grade q v → Above grade q (d.d v)

/-- The differential increases a filtration by at least the given amount. -/
abbrev RaisesFiltration (grade : α → Int) (step : Int) (d : Complex α) : Prop :=
  ∀ {q v}, Above grade q v → Above grade (q + step) (d.d v)

/-- The two differential operators agree in the first two filtration layers. -/
abbrev Agree (grade : α → Int) (d₀ d₁ : Complex α) : Prop :=
  ∀ {q v}, Above grade q v → ∀ a, grade a < q + 2 → d₀.d v a = d₁.d v a

abbrev RaisesDegree (grade : α → Int) (d : Complex α) : Prop :=
  ∀ {p v}, supportedIn grade p v → supportedIn grade (p + 1) (d.d v)

namespace Complex

def zeroClass (d : Complex α) : d.Homology := Quotient.mk _ ⟨zero, d.map_zero⟩

/-- This homology class admits a cycle in the specified degree. -/
def classInDegree (d : Complex α) (grade : α → Int) (p : Int) (h : d.Homology) : Prop :=
  ∃ v : d.Cycle, supportedIn grade p v.val ∧ Quotient.mk _ v = h

/-- This homology class admits a cycle at or above the specified filtration level. -/
def classAbove (d : Complex α) (grade : α → Int) (q : Int) (h : d.Homology) : Prop :=
  ∃ v : d.Cycle, Above grade q v.val ∧ Quotient.mk _ v = h

end Complex

theorem basis_above [DecidableEq α] (grade : α → Int) (a : α) :
    Above grade (grade a) (basis a) := by
  intro b lt
  have ne : a ≠ b := fun eq => (Int.lt_irrefl _) (eq ▸ lt)
  simp [basis, ne]

namespace Entry

variable [DecidableEq α] {d₀ d₁ : Complex α} (e : Entry d₀) {grade : α → Int}

/-- The pivot on the associated graded also occurs in the filtered differential. -/
def onFiltered (same : grade e.source = grade e.target) (agree : Agree grade d₀ d₁) : Entry d₁ :=
  ⟨e.source, e.target, e.distinct, by
    rw [← agree (basis_above grade e.source) e.target (by omega)]
    exact e.nonzero⟩

private theorem extend_above {q : Int} {v : Vector e.Surviving}
    (support : Above (fun a : e.Surviving => grade a.val) q v) : Above grade q (e.extend v) := by
  intro a below
  unfold extend
  split
  · exact support _ below
  · rfl

/-- Canceling a pivot within one filtration level preserves the filtration. -/
theorem reduced_preserves (same : grade e.source = grade e.target) (keep : Preserves grade d₀) :
    Preserves (fun a : e.Surviving => grade a.val) e.reduced := by
  intro q v support a below
  change grade a.val < q at below
  have input := e.extend_above support
  rw [e.reduced_apply]
  change ((d₀.d (e.extend v) a.val) ^^
    (d₀.d (e.extend v) e.target && d₀.d (basis e.source) a.val)) = false
  rw [keep input a.val below, Bool.false_xor]
  by_cases targetBelow : grade e.target < q
  · rw [keep input e.target targetBelow, Bool.false_and]
  · have aBelow : grade a.val < grade e.source := by omega
    rw [keep (basis_above grade e.source) a.val aBelow, Bool.and_false]

/-- A pivot of minimum filtration increase preserves that lower bound. -/
theorem reduced_raises_filtration {step : Int}
    (gap : grade e.target - grade e.source ≤ step) (shift : RaisesFiltration grade step d₀) :
    RaisesFiltration (fun a : e.Surviving => grade a.val) step e.reduced := by
  intro q v support a below
  change grade a.val < q + step at below
  have input := e.extend_above support
  rw [e.reduced_apply]
  change ((d₀.d (e.extend v) a.val) ^^
    (d₀.d (e.extend v) e.target && d₀.d (basis e.source) a.val)) = false
  rw [shift input a.val below, Bool.false_xor]
  by_cases targetBelow : grade e.target < q + step
  · rw [shift input e.target targetBelow, Bool.false_and]
  · have aBelow : grade a.val < grade e.source + step := by omega
    rw [shift (basis_above grade e.source) a.val aBelow, Bool.and_false]

private theorem h_lowers_filtration {q step : Int} {v : Vector α}
    (gap : grade e.target - grade e.source ≤ step) (support : Above grade (q + step) v) :
    Above grade q (e.h v) := by
  intro a below
  by_cases eq : a = e.source
  · subst a
    have targetBelow : grade e.target < q + step := by omega
    simp [Entry.h, scale, support _ targetBelow]
  · simp [Entry.h, scale, basis, Ne.symm eq]

private theorem project_above {q step : Int} {v : Vector α}
    (gap : grade e.target - grade e.source ≤ step) (shift : RaisesFiltration grade step d₀)
    (support : Above grade q v) : Above grade q (e.project v) := by
  have hl : Above grade (q - step) (e.h v) := e.h_lowers_filtration gap
    (by simpa only [Int.sub_add_cancel] using support)
  have left : Above grade q (d₀.d (e.h v)) := by simpa only [Int.sub_add_cancel] using shift hl
  have right : Above grade q (e.h (d₀.d v)) := e.h_lowers_filtration gap (shift support)
  intro a below
  simp [Entry.project, add, support a below, left a below, right a below]

theorem retract_above {q step : Int} {v : Vector α}
    (gap : grade e.target - grade e.source ≤ step) (shift : RaisesFiltration grade step d₀)
    (support : Above grade q v) : Above (fun a : e.Surviving => grade a.val) q (e.retract v) :=
  fun a ha => e.project_above gap shift support a.val ha

theorem inclusion_above {q step : Int} {v : Vector e.Surviving}
    (gap : grade e.target - grade e.source ≤ step) (shift : RaisesFiltration grade step d₀)
    (support : Above (fun a : e.Surviving => grade a.val) q v) : Above grade q (e.inclusion v) :=
  e.project_above gap shift (e.extend_above support)

theorem homotopy_above {q step : Int} {v : Vector α}
    (gap : grade e.target - grade e.source ≤ step) (support : Above grade q v) :
    Above grade (q - step) (e.h v) :=
  e.h_lowers_filtration gap (by simpa only [Int.sub_add_cancel] using support)

/-- Cancellation at the least available filtration increase induces a filtered map on homology. -/
theorem fromHomology_above {step q : Int} (gap : grade e.target - grade e.source ≤ step)
    (shift : RaisesFiltration grade step d₀) {h : d₀.Homology} (support : d₀.classAbove grade q h) :
    e.reduced.classAbove (fun a : e.Surviving => grade a.val) q (e.fromHomology h) := by
  obtain ⟨u, hu, rfl⟩ := support
  refine ⟨⟨e.retract u.val, ?_⟩, fun a ha => e.project_above gap shift hu a.val ha, rfl⟩
  rw [← e.retract_chain, u.property, e.retract_zero]

theorem onHomology_above {step q : Int} (gap : grade e.target - grade e.source ≤ step)
    (shift : RaisesFiltration grade step d₀) {h : e.reduced.Homology}
    (support : e.reduced.classAbove (fun a : e.Surviving => grade a.val) q h) :
    d₀.classAbove grade q (e.onHomology h) := by
  obtain ⟨u, hu, rfl⟩ := support
  refine ⟨⟨e.inclusion u.val, ?_⟩, e.inclusion_above gap shift hu, rfl⟩
  rw [← e.include_chain, u.property, e.inclusion_zero]

theorem classAbove_cancel_iff {step q : Int} (gap : grade e.target - grade e.source ≤ step)
    (shift : RaisesFiltration grade step d₀) (h : d₀.Homology) :
    d₀.classAbove grade q h ↔ e.reduced.classAbove (fun a : e.Surviving => grade a.val) q (e.fromHomology h) := by
  refine ⟨e.fromHomology_above gap shift, fun support => ?_⟩
  have lifted := e.onHomology_above gap shift support
  rw [e.onHomology_fromHomology] at lifted
  exact lifted

/-- Cancellation of a pair in adjacent chain degrees retains the degree-one differential. -/
theorem reduced_raises_degree (adjacent : grade e.target = grade e.source + 1)
    (shift : RaisesDegree grade d₀) : RaisesDegree (fun a : e.Surviving => grade a.val) e.reduced := by
  intro p v hv
  have undo (q : Int) : (q - 1) + 1 = q := by omega
  have undo' (q : Int) : (q + 1) - 1 = q := by omega
  have back : grade e.source = grade e.target - 1 := by omega
  have included := e.inclusion_supported grade (· + 1) (· - 1) undo undo' back shift hv
  exact e.retract_supported grade (· + 1) (· - 1) undo undo' back shift (shift included)

theorem fromHomology_zeroClass : e.fromHomology d₀.zeroClass = e.reduced.zeroClass := by
  apply congrArg (Quotient.mk _)
  exact Subtype.ext e.retract_zero

theorem fromHomology_degree (adjacent : grade e.target = grade e.source + 1)
    (shift : RaisesDegree grade d₀) {p : Int} {h : d₀.Homology}
    (support : d₀.classInDegree grade p h) :
    e.reduced.classInDegree (fun a : e.Surviving => grade a.val) p (e.fromHomology h) := by
  obtain ⟨u, hu, rfl⟩ := support
  have undo (q : Int) : (q - 1) + 1 = q := by omega
  have undo' (q : Int) : (q + 1) - 1 = q := by omega
  have back : grade e.source = grade e.target - 1 := by omega
  refine ⟨⟨e.retract u.val, ?_⟩, e.retract_supported grade (· + 1) (· - 1) undo undo' back shift hu, rfl⟩
  rw [← e.retract_chain, u.property, e.retract_zero]

/-- After canceling the same pivot in both complexes, the new differentials
still agree in the first two filtration layers. -/
theorem reduced_agree (same : grade e.source = grade e.target)
    (keep₀ : Preserves grade d₀) (keep₁ : Preserves grade d₁) (agree : Agree grade d₀ d₁) :
    Agree (fun a : e.Surviving => grade a.val) e.reduced (e.onFiltered same agree).reduced := by
  intro q v support a below
  let e₁ := e.onFiltered same agree
  have input := e.extend_above support
  change grade a.val < q + 2 at below
  calc
    e.reduced.d v a = _ := congrFun (e.reduced_apply v) a
    _ = e₁.restrict (add (d₁.d (e₁.extend v)) (scale (d₁.d (e₁.extend v) e₁.target) (d₁.d (basis e₁.source)))) a := by
      change ((d₀.d (e.extend v) a.val) ^^ (d₀.d (e.extend v) e.target && d₀.d (basis e.source) a.val)) =
        ((d₁.d (e.extend v) a.val) ^^ (d₁.d (e.extend v) e.target && d₁.d (basis e.source) a.val))
      rw [agree input a.val below]
      by_cases targetBelow : grade e.target < q
      · simp [keep₀ input e.target targetBelow, keep₁ input e.target targetBelow]
      by_cases targetNear : grade e.target < q + 2
      · have aNear : grade a.val < grade e.source + 2 := by omega
        rw [agree input e.target targetNear, agree (basis_above grade e.source) a.val aNear]
      · have aBelow : grade a.val < grade e.source := by omega
        rw [keep₀ (basis_above grade e.source) a.val aBelow,
          keep₁ (basis_above grade e.source) a.val aBelow]
        simp
    _ = _ := (congrFun (e₁.reduced_apply v) a).symm

end Entry

end Jones.Khovanov.Pivot
