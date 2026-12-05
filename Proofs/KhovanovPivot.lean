import Init.Data.Bool

/-!
# Cancellation at a nonzero differential coefficient over F₂

The pivot splits off a contractible pair. The two maps below compare the
homology of the updated smaller differential with the original one.
-/

namespace Jones.Khovanov.Pivot

abbrev Vector (α : Type) := α → Bool

def zero : Vector α := fun _ => false

def add (u v : Vector α) : Vector α := fun a => u a ^^ v a

def scale (b : Bool) (v : Vector α) : Vector α := fun a => b && v a

local infixl:65 " +ᵥ " => add

@[simp] theorem zero_add (v : Vector α) : zero +ᵥ v = v := by
  funext a
  exact Bool.false_xor _

@[simp] theorem add_zero (v : Vector α) : v +ᵥ zero = v := by
  funext a
  exact Bool.xor_false _

@[simp] theorem add_self (v : Vector α) : v +ᵥ v = zero := by
  funext a
  exact Bool.xor_self _

theorem add_assoc (u v w : Vector α) : (u +ᵥ v) +ᵥ w = u +ᵥ (v +ᵥ w) := by
  funext a
  exact Bool.xor_assoc _ _ _

theorem add_comm (u v : Vector α) : u +ᵥ v = v +ᵥ u := by
  funext a
  exact Bool.xor_comm _ _

@[simp] theorem scale_false (v : Vector α) : scale false v = zero := rfl
@[simp] theorem scale_true (v : Vector α) : scale true v = v := rfl

theorem scale_add_scalar (a b : Bool) (v : Vector α) :
    scale (a ^^ b) v = scale a v +ᵥ scale b v := by
  funext i
  exact Bool.and_xor_distrib_right a b (v i)

def basis [DecidableEq α] (i : α) : Vector α := fun j => decide (i = j)

/-- The nonzero coordinates lie in one specified grading. -/
def supportedIn (degree : α → γ) (q : γ) (v : Vector α) : Prop :=
  ∀ a, degree a ≠ q → v a = false

theorem supportedIn.add {degree : α → γ} {q : γ} {u v : Vector α}
    (hu : supportedIn degree q u) (hv : supportedIn degree q v) :
    supportedIn degree q (u +ᵥ v) := by
  intro a ha
  change (u a ^^ v a) = false
  rw [hu a ha, hv a ha]
  rfl

structure Complex (α : Type) where
  d : Vector α → Vector α
  map_zero : d zero = zero
  map_add : ∀ u v, d (u +ᵥ v) = d u +ᵥ d v
  square_zero : ∀ v, d (d v) = zero

attribute [simp] Complex.map_zero Complex.map_add Complex.square_zero

namespace Complex

theorem map_scale (d : Complex α) (b : Bool) (v : Vector α) :
    d.d (scale b v) = scale b (d.d v) := by
  cases b <;> simp

abbrev Cycle (d : Complex α) := {v : Vector α // d.d v = zero}

def homologous (d : Complex α) (u v : d.Cycle) : Prop :=
  ∃ w, d.d w = u.val +ᵥ v.val

def homologySetoid (d : Complex α) : Setoid d.Cycle where
  r := d.homologous
  iseqv := by
    constructor
    · intro u
      exact ⟨zero, by simp⟩
    · rintro u v ⟨w, hw⟩
      exact ⟨w, by rw [hw, add_comm]⟩
    · rintro u v w ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨x +ᵥ y, ?_⟩
      rw [d.map_add, hx, hy, ← add_assoc, add_assoc u.val v.val v.val]
      simp

def Homology (d : Complex α) := Quotient d.homologySetoid

end Complex

/-- A nonzero entry from `source` to a distinct `target`. -/
structure Entry [DecidableEq α] (d : Complex α) where
  source : α
  target : α
  distinct : source ≠ target
  nonzero : d.d (basis source) target = true

namespace Entry

variable [DecidableEq α] {d : Complex α} (e : Entry d)

def h (v : Vector α) : Vector α := scale (v e.target) (basis e.source)

@[simp] theorem h_zero : e.h zero = zero := rfl

theorem h_add (u v : Vector α) : e.h (u +ᵥ v) = e.h u +ᵥ e.h v :=
  scale_add_scalar _ _ _

theorem h_apply_of_target_zero {v : Vector α} (hv : v e.target = false) :
    e.h v = zero := by simp [h, hv]

private theorem d_h_target (v : Vector α) : d.d (e.h v) e.target = v e.target := by
  rw [h, d.map_scale]
  change (v e.target && d.d (basis e.source) e.target) = _
  rw [e.nonzero, Bool.and_true]

/-- Retain the component orthogonal to the canceled pair. -/
def project (v : Vector α) : Vector α := (v +ᵥ d.d (e.h v)) +ᵥ e.h (d.d v)

@[simp] theorem project_zero : e.project zero = zero := by simp [project]

theorem project_add (u v : Vector α) : e.project (u +ᵥ v) = e.project u +ᵥ e.project v := by
  simp only [project, h_add, Complex.map_add]
  funext a
  simp [add, Bool.xor_comm, Bool.xor_left_comm]

theorem project_chain (v : Vector α) : e.project (d.d v) = d.d (e.project v) := by
  simp [project]

theorem project_target (v : Vector α) : e.project v e.target = false := by
  have ha : e.h (d.d v) e.target = false := by simp [h, scale, basis, e.distinct]
  simp only [project, add, d_h_target, Bool.xor_self, ha]

theorem project_cycle_target (v : Vector α) : d.d (e.project v) e.target = false := by
  rw [← e.project_chain, e.project_target]

theorem project_fix {v : Vector α} (ht : v e.target = false) (hdt : d.d v e.target = false) :
    e.project v = v := by
  rw [project, e.h_apply_of_target_zero ht, e.h_apply_of_target_zero hdt]
  simp

theorem project_idempotent (v : Vector α) : e.project (e.project v) = e.project v :=
  e.project_fix (e.project_target v) (e.project_cycle_target v)

private theorem project_basis_source : e.project (basis e.source) = zero := by
  have he : basis e.source e.target = false := by simp [basis, e.distinct]
  have hi : e.h (d.d (basis e.source)) = basis e.source := by simp [h, e.nonzero]
  rw [project, e.h_apply_of_target_zero he, hi]
  simp

/-- Coordinates that survive the cancellation. -/
abbrev Surviving : Type := {a : α // a ≠ e.source ∧ a ≠ e.target}

def restrict (v : Vector α) : Vector e.Surviving := fun a => v a.val

def extend (w : Vector e.Surviving) : Vector α := fun a =>
  if ha : a ≠ e.source ∧ a ≠ e.target then w ⟨a, ha⟩ else false

@[simp] theorem restrict_extend (w : Vector e.Surviving) : e.restrict (e.extend w) = w := by
  funext a
  exact dite_eq_left a.property

@[simp] theorem extend_zero : e.extend zero = zero := by
  funext a
  simp [extend, zero]

@[simp] theorem restrict_zero : e.restrict zero = zero := rfl

@[simp] theorem extend_add (u v : Vector e.Surviving) :
    e.extend (u +ᵥ v) = e.extend u +ᵥ e.extend v := by
  funext a
  by_cases ha : a ≠ e.source ∧ a ≠ e.target <;> simp [extend, ha, add]

@[simp] theorem restrict_add (u v : Vector α) :
    e.restrict (u +ᵥ v) = e.restrict u +ᵥ e.restrict v := rfl

private theorem extend_target (w : Vector e.Surviving) : e.extend w e.target = false := by
  simp [extend]

private theorem restrict_h (v : Vector α) : e.restrict (e.h v) = zero := by
  funext a
  simp [restrict, h, scale, basis, Ne.symm a.property.1, zero]

def inclusion (w : Vector e.Surviving) : Vector α := e.project (e.extend w)

def retract (v : Vector α) : Vector e.Surviving := e.restrict (e.project v)

@[simp] theorem inclusion_zero : e.inclusion zero = zero := by simp [inclusion]
@[simp] theorem retract_zero : e.retract zero = zero := by simp [retract]

@[simp] theorem inclusion_add (u v : Vector e.Surviving) :
    e.inclusion (u +ᵥ v) = e.inclusion u +ᵥ e.inclusion v := by
  simp [inclusion, e.project_add]

@[simp] theorem retract_add (u v : Vector α) :
    e.retract (u +ᵥ v) = e.retract u +ᵥ e.retract v := by
  simp [retract, e.project_add]

theorem retract_include (w : Vector e.Surviving) : e.retract (e.inclusion w) = w := by
  rw [retract, inclusion, e.project_idempotent, project,
    e.h_apply_of_target_zero (e.extend_target w)]
  simp [e.restrict_h]

private theorem extend_restrict {v : Vector α} (ht : v e.target = false) :
    e.extend (e.restrict v) +ᵥ scale (v e.source) (basis e.source) = v := by
  funext a
  by_cases ha : a = e.source
  · subst a
    simp [add, extend, scale, basis]
  · by_cases hb : a = e.target
    · subst a
      simp [add, extend, scale, basis, e.distinct, ht]
    · simp [add, extend, restrict, scale, basis, ha, hb, Ne.symm ha]

theorem include_retract (v : Vector α) : e.inclusion (e.retract v) = e.project v := by
  have fix := e.extend_restrict (e.project_target v)
  have he := congrArg e.project fix
  rw [e.project_add, e.project_idempotent] at he
  cases h : e.project v e.source <;>
    simpa [inclusion, retract, h, e.project_basis_source] using he

/-- The smaller differential after removing the pivot pair. -/
def reduced : Complex e.Surviving where
  d w := e.retract (d.d (e.inclusion w))
  map_zero := by simp [retract, inclusion]
  map_add u v := by simp [retract, inclusion, e.project_add]
  square_zero w := by
    change e.retract (d.d (e.inclusion (e.retract (d.d (e.inclusion w))))) = zero
    rw [e.include_retract, e.project_chain, Complex.square_zero]
    simp [retract]

theorem include_chain (w : Vector e.Surviving) :
    e.inclusion (e.reduced.d w) = d.d (e.inclusion w) := by
  change e.inclusion (e.retract (d.d (e.inclusion w))) = _
  rw [e.include_retract, e.project_chain]
  simp [inclusion, e.project_idempotent]

theorem retract_chain (v : Vector α) :
    e.retract (d.d v) = e.reduced.d (e.retract v) := by
  change e.retract (d.d v) = e.retract (d.d (e.inclusion (e.retract v)))
  rw [e.include_retract, ← e.project_chain]
  simp [retract, e.project_idempotent]

/-- The composition on the full complex is homotopic to the identity. -/
theorem homotopy (v : Vector α) :
    e.inclusion (e.retract v) = (v +ᵥ d.d (e.h v)) +ᵥ e.h (d.d v) :=
  e.include_retract v

private def includeCycle (v : e.reduced.Cycle) : d.Cycle :=
  ⟨e.inclusion v.val, by rw [← e.include_chain, v.property]; exact e.inclusion_zero⟩

private def retractCycle (v : d.Cycle) : e.reduced.Cycle :=
  ⟨e.retract v.val, by rw [← e.retract_chain, v.property]; exact e.retract_zero⟩

def onHomology (v : e.reduced.Homology) : d.Homology :=
  Quotient.lift (fun s => Quotient.mk _ (e.includeCycle s))
    (by
      rintro s t ⟨w, hw⟩
      apply Quotient.sound
      refine ⟨e.inclusion w, ?_⟩
      change d.d (e.inclusion w) = e.inclusion s.val +ᵥ e.inclusion t.val
      rw [← e.include_chain, hw, e.inclusion_add])
    v

def fromHomology (v : d.Homology) : e.reduced.Homology :=
  Quotient.lift (fun s => Quotient.mk _ (e.retractCycle s))
    (by
      rintro s t ⟨w, hw⟩
      apply Quotient.sound
      refine ⟨e.retract w, ?_⟩
      change e.reduced.d (e.retract w) = e.retract s.val +ᵥ e.retract t.val
      rw [← e.retract_chain, hw, e.retract_add])
    v

theorem fromHomology_onHomology (v : e.reduced.Homology) :
    e.fromHomology (e.onHomology v) = v := by
  refine Quotient.inductionOn v fun x => ?_
  change Quotient.mk _ (e.retractCycle (e.includeCycle x)) = Quotient.mk _ x
  congr 1
  exact Subtype.ext (e.retract_include x.val)

theorem onHomology_fromHomology (v : d.Homology) :
    e.onHomology (e.fromHomology v) = v := by
  refine Quotient.inductionOn v fun x => ?_
  change Quotient.mk _ (e.includeCycle (e.retractCycle x)) = Quotient.mk _ x
  apply Quotient.sound
  refine ⟨e.h x.val, ?_⟩
  change d.d (e.h x.val) = e.inclusion (e.retract x.val) +ᵥ x.val
  rw [e.homotopy, x.property, e.h_zero, add_zero, add_comm x.val]
  rw [add_assoc, add_self, add_zero]

/-- The contraction shifts each homogeneous vector in the opposite direction
to the differential. -/
theorem h_supported (degree : α → γ) (down : γ → γ)
    (adjacent : degree e.source = down (degree e.target))
    {i : γ} {v : Vector α} (hv : supportedIn degree i v) :
    supportedIn degree (down i) (e.h v) := by
  intro a notDegree
  by_cases ha : a = e.source
  · subst a
    have ht : degree e.target ≠ i := fun same => notDegree (adjacent.trans (congrArg down same))
    simp [h, scale, hv _ ht]
  · simp [h, scale, basis, Ne.symm ha]

theorem project_supported (degree : α → γ) (up down : γ → γ)
    (up_down : ∀ i, up (down i) = i) (down_up : ∀ i, down (up i) = i)
    (adjacent : degree e.source = down (degree e.target))
    (shift : ∀ {i : γ} {v : Vector α}, supportedIn degree i v →
      supportedIn degree (up i) (d.d v))
    {i : γ} {v : Vector α} (hv : supportedIn degree i v) :
    supportedIn degree i (e.project v) := by
  have hd : supportedIn degree i (d.d (e.h v)) := by
    simpa only [up_down] using shift (e.h_supported degree down adjacent hv)
  have hh : supportedIn degree i (e.h (d.d v)) := by
    simpa only [down_up] using e.h_supported degree down adjacent (shift hv)
  exact (hv.add hd).add hh

theorem inclusion_supported (degree : α → γ) (up down : γ → γ)
    (up_down : ∀ i, up (down i) = i) (down_up : ∀ i, down (up i) = i)
    (adjacent : degree e.source = down (degree e.target))
    (shift : ∀ {i : γ} {v : Vector α}, supportedIn degree i v →
      supportedIn degree (up i) (d.d v))
    {i : γ} {w : Vector e.Surviving} (hw : supportedIn (fun a => degree a.val) i w) :
    supportedIn degree i (e.inclusion w) := by
  unfold inclusion
  apply e.project_supported degree up down up_down down_up adjacent shift
  intro a ha
  unfold extend
  split
  · exact hw _ ha
  · rfl

theorem retract_supported (degree : α → γ) (up down : γ → γ)
    (up_down : ∀ i, up (down i) = i) (down_up : ∀ i, down (up i) = i)
    (adjacent : degree e.source = down (degree e.target))
    (shift : ∀ {i : γ} {v : Vector α}, supportedIn degree i v →
      supportedIn degree (up i) (d.d v))
    {i : γ} {v : Vector α} (hv : supportedIn degree i v) :
    supportedIn (fun a : e.Surviving => degree a.val) i (e.retract v) :=
  fun a ha => e.project_supported degree up down up_down down_up adjacent shift hv a.val ha

/-- An executable pivot update adds the pivot column to each column
whose coefficient at the pivot target is nonzero. -/
theorem reduced_apply (w : Vector e.Surviving) :
    e.reduced.d w =
      e.restrict (d.d (e.extend w) +ᵥ scale (d.d (e.extend w) e.target) (d.d (basis e.source))) := by
  change e.restrict (e.project (d.d (e.project (e.extend w)))) = _
  rw [e.project_chain, e.project_idempotent, ← e.project_chain, project]
  simp only [e.restrict_add, e.restrict_h, add_zero]
  simp [h, d.map_scale]

theorem extend_basis (s : e.Surviving) : e.extend (basis s) = basis s.val := by
  funext t
  by_cases ht : t ≠ e.source ∧ t ≠ e.target
  · simp [extend, basis, ht, Subtype.ext_iff]
  · have ne : s.val ≠ t := fun h => ht (h ▸ s.property)
    simp [extend, basis, ht, ne]

/-- A surviving matrix entry changes by the product of the two entries
incident to the canceled pair. -/
theorem reduced_coefficient (s t : e.Surviving) :
    e.reduced.d (basis s) t = (d.d (basis s.val) t.val ^^
      (d.d (basis s.val) e.target && d.d (basis e.source) t.val)) := by
  rw [e.reduced_apply, e.extend_basis]
  rfl

end Entry
end Jones.Khovanov.Pivot
