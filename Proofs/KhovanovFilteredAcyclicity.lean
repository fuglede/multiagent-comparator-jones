import Proofs.KhovanovFilteredPivot

namespace Jones.Khovanov.Pivot

variable {α : Type}

/-- The subcomplex above the cutoff contains a preimage of this vector. -/
def BoundsAbove (d : Complex α) (grade : α → Int) (cutoff : Int) (z : Vector α) : Prop :=
  ∃ w, Above grade cutoff w ∧ d.d w = z

/-- Every cycle in the upper filtration is a boundary there. -/
def AcyclicAbove (d : Complex α) (grade : α → Int) (cutoff : Int) : Prop :=
  ∀ z, Above grade cutoff z → d.d z = zero → BoundsAbove d grade cutoff z

/-- Every cycle in the quotient by the upper filtration is a boundary
in that quotient. Vectors are represented in the original complex. -/
def AcyclicBelow (d : Complex α) (grade : α → Int) (cutoff : Int) : Prop :=
  ∀ z, Above grade cutoff (d.d z) → ∃ w, Above grade cutoff (add (d.d w) z)

theorem Above.add {grade : α → Int} {q : Int} {u v : Vector α}
    (hu : Above grade q u) (hv : Above grade q v) : Above grade q (add u v) := by
  intro t below
  change (u t ^^ v t) = false
  rw [hu t below, hv t below]
  rfl

theorem acyclicAbove_of_all_below (d : Complex α) (grade : α → Int) (q : Int)
    (below : ∀ t, grade t < q) : AcyclicAbove d grade q := by
  intro z high _
  refine ⟨zero, fun _ _ => rfl, d.map_zero.trans ?_⟩
  exact funext fun t => (high t (below t)).symm

theorem acyclicBelow_of_all_above (d : Complex α) (grade : α → Int) (q : Int)
    (above : ∀ t, q ≤ grade t) : AcyclicBelow d grade q := by
  intro z _
  exact ⟨zero, fun t below => (Int.not_lt_of_ge (above t) below).elim⟩

namespace Entry

variable [DecidableEq α] {d : Complex α} (e : Entry d) {grade : α → Int} {q step : Int}

private theorem h_above_of_same_side
    (side : grade e.source < q → grade e.target < q) {z : Vector α}
    (above : Above grade q z) : Above grade q (e.h z) := by
  intro t ht
  by_cases eq : t = e.source
  · subst t
    rw [e.h_apply_of_target_zero (above _ (side ht))]
    rfl
  · simp [Entry.h, scale, basis, Ne.symm eq]

/-- A boundary in the reduced upper subcomplex lifts across a pivot
whose homotopy preserves the cut. -/
theorem boundsAbove_of_retract (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) (side : grade e.source < q → grade e.target < q)
    {z : Vector α} (above : Above grade q z) (closed : d.d z = zero)
    (bounds : BoundsAbove e.reduced (fun t => grade t.val) q (e.retract z)) : BoundsAbove d grade q z := by
  obtain ⟨w,high,boundary⟩ := bounds
  refine ⟨add (e.inclusion w) (e.h z), (e.inclusion_above gap raises high).add (e.h_above_of_same_side side above), ?_⟩
  rw [d.map_add, ← e.include_chain, boundary, e.include_retract]
  have hZero : e.h (d.d z) = zero := by
    rw [closed]
    exact e.h_apply_of_target_zero rfl
  unfold project
  rw [hZero, add_zero, add_assoc, add_self, add_zero]

/-- A pivot whose homotopy preserves the cutoff can be canceled inside
the upper subcomplex. -/
theorem acyclicAbove_of_reduced (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) (side : grade e.source < q → grade e.target < q)
    (acyclic : AcyclicAbove e.reduced (fun t => grade t.val) q) : AcyclicAbove d grade q := by
  intro z above closed
  have loweredClosed : e.reduced.d (e.retract z) = zero := by rw [← e.retract_chain, closed, e.retract_zero]
  exact e.boundsAbove_of_retract gap raises side above closed
    (acyclic (e.retract z) (e.retract_above gap raises above) loweredClosed)

/-- A pivot whose homotopy preserves the cutoff can also be canceled
in the quotient by the upper subcomplex. -/
theorem acyclicBelow_of_reduced (gap : grade e.target - grade e.source ≤ step)
    (raises : RaisesFiltration grade step d) (side : grade e.source < q → grade e.target < q)
    (acyclic : AcyclicBelow e.reduced (fun t => grade t.val) q) : AcyclicBelow d grade q := by
  intro z closedBelow
  have projected : Above (fun t : e.Surviving => grade t.val) q (e.reduced.d (e.retract z)) := by
    rw [← e.retract_chain]
    exact e.retract_above gap raises closedBelow
  obtain ⟨w,hw⟩ := acyclic (e.retract z) projected
  have moved := (e.inclusion_above gap raises hw).add (e.h_above_of_same_side side closedBelow)
  refine ⟨add (e.inclusion w) (e.h z), ?_⟩
  have form : add (d.d (add (e.inclusion w) (e.h z))) z =
      add (e.inclusion (add (e.reduced.d w) (e.retract z))) (e.h (d.d z)) := by
    rw [d.map_add, e.inclusion_add, e.include_chain, e.include_retract]
    unfold project
    funext t
    simp only [add]
    cases d.d (e.inclusion w) t <;> cases d.d (e.h z) t <;> cases z t <;> cases e.h (d.d z) t <;> rfl
  rw [form]
  exact moved

end Entry
end Jones.Khovanov.Pivot
