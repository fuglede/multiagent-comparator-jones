import Proofs.KhovanovRationalFilteredTransfer

/-! Cancel an arbitrary nonzero differential coefficient over ℚ and
retain the surviving coordinates. -/

namespace Jones.Khovanov.RationalFiltration

variable {α : Type} [DecidableEq α]

def basisVector (s : α) : Cochain α := fun x => if x = s then 1 else 0

structure Pivot (d : Linear α) where
  source : α
  target : α
  distinct : source ≠ target
  nonzero : d (basisVector source) target ≠ 0

namespace Pivot

variable {d : Linear α} (e : Pivot d)

/-- The nonzero coefficient at the pivot source and target. -/
def entry : Rat := d (basisVector e.source) e.target

def homotopy : Linear α where
  map := fun v => scale (v e.target / e.entry) (basisVector e.source)
  map_add u v := by
    funext x
    unfold scale add
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  map_scale a v := by
    funext x
    unfold scale
    rw [Rat.div_def, Rat.div_def]
    grind

def project : Linear α := ((Linear.identity α).minus (d.comp e.homotopy)).minus (e.homotopy.comp d)

theorem project_def (v : Cochain α) :
    e.project v = sub (sub v (d (e.homotopy v))) (e.homotopy (d v)) := rfl

private theorem homotopy_off_source (v : Cochain α) {t : α} (away : t ≠ e.source) : e.homotopy v t = 0 := by
  change (v e.target / e.entry) * basisVector e.source t = 0
  simp [basisVector, away, Rat.mul_zero]

private theorem homotopy_of_target_zero (v : Cochain α) (h : v e.target = 0) : e.homotopy v = zero := by
  funext t
  change (v e.target / e.entry) * basisVector e.source t = 0
  rw [h, Rat.div_def, Rat.zero_mul, Rat.zero_mul]

private theorem differential_homotopy_target (v : Cochain α) : d (e.homotopy v) e.target = v e.target := by
  change d (scale (v e.target / e.entry) (basisVector e.source)) e.target = v e.target
  rw [d.map_scale]
  exact Rat.div_mul_cancel e.nonzero

theorem project_target (v : Cochain α) : e.project v e.target = 0 := by
  rw [project_def]
  change v e.target - d (e.homotopy v) e.target - e.homotopy (d v) e.target = 0
  rw [e.differential_homotopy_target, e.homotopy_off_source _ e.distinct.symm]
  grind

theorem project_chain (square : ∀ v, d (d v) = zero) (v : Cochain α) : e.project (d v) = d (e.project v) := by
  rw [project_def, project_def, d.map_sub, d.map_sub, square, square, e.homotopy.map_zero]
  funext x
  unfold sub zero
  grind

theorem project_fix (v : Cochain α) (h : v e.target = 0) (hd : d v e.target = 0) : e.project v = v := by
  rw [project_def, e.homotopy_of_target_zero v h, e.homotopy_of_target_zero (d v) hd, d.map_zero]
  funext x
  unfold sub zero
  grind

theorem project_idempotent (square : ∀ v, d (d v) = zero) (v : Cochain α) : e.project (e.project v) = e.project v := by
  apply e.project_fix _ (e.project_target v)
  rw [← e.project_chain square]
  exact e.project_target (d v)

theorem project_basis_source : e.project (basisVector e.source) = zero := by
  have first : e.homotopy (basisVector e.source) = zero := e.homotopy_of_target_zero _ (by
    simp [basisVector, e.distinct.symm])
  have second : e.homotopy (d (basisVector e.source)) = basisVector e.source := by
    funext x
    change (e.entry / e.entry) * basisVector e.source x = basisVector e.source x
    rw [Rat.div_def, Rat.mul_inv_cancel e.entry e.nonzero, Rat.one_mul]
  rw [project_def, first, d.map_zero, second]
  funext x
  unfold sub zero
  grind

abbrev Surviving : Type := {s : α // s ≠ e.source ∧ s ≠ e.target}

def restrict : Linear α e.Surviving where
  map := fun v s => v s.val
  map_add _ _ := rfl
  map_scale _ _ := rfl

def extend : Linear e.Surviving α where
  map := fun v s => if h : s ≠ e.source ∧ s ≠ e.target then v ⟨s,h⟩ else 0
  map_add u v := by
    funext s
    change (if h : s ≠ e.source ∧ s ≠ e.target then add u v ⟨s,h⟩ else 0) = _
    by_cases h : s ≠ e.source ∧ s ≠ e.target <;> simp [add, h, Rat.zero_add]
  map_scale a v := by
    funext s
    change (if h : s ≠ e.source ∧ s ≠ e.target then scale a v ⟨s,h⟩ else 0) = _
    by_cases h : s ≠ e.source ∧ s ≠ e.target <;> simp [scale, h, Rat.mul_zero]

def inclusion : Linear e.Surviving α := e.project.comp e.extend
def retraction : Linear α e.Surviving := e.restrict.comp e.project

theorem retraction_inclusion (square : ∀ v, d (d v) = zero) (v : Cochain e.Surviving) :
    e.retraction (e.inclusion v) = v := by
  change e.restrict (e.project (e.project (e.extend v))) = v
  rw [e.project_idempotent square, e.project_def]
  have zeroTarget : e.extend v e.target = 0 := by
    change (if h : e.target ≠ e.source ∧ e.target ≠ e.target then v ⟨e.target,h⟩ else 0) = 0
    simp
  rw [e.homotopy_of_target_zero _ zeroTarget, d.map_zero]
  funext t
  change e.extend v t.val - 0 - e.homotopy (d (e.extend v)) t.val = v t
  rw [e.homotopy_off_source _ t.property.1]
  have extended : e.extend v t.val = v t := by
    change (if h : t.val ≠ e.source ∧ t.val ≠ e.target then v ⟨t.val,h⟩ else 0) = v t
    rw [dite_eq_left t.property]
  rw [extended]
  grind

theorem inclusion_retraction (square : ∀ v, d (d v) = zero) (v : Cochain α) :
    e.inclusion (e.retraction v) = e.project v := by
  let w := e.project v
  have decomposition : add (e.extend (e.restrict w)) (scale (w e.source) (basisVector e.source)) = w := by
    funext s
    change (if h : s ≠ e.source ∧ s ≠ e.target then w s else 0) + w e.source * basisVector e.source s = w s
    by_cases source : s = e.source
    · subst s
      simp [basisVector, Rat.mul_one, Rat.zero_add]
    · by_cases target : s = e.target
      · subst s
        simp [basisVector, source, w, e.project_target, Rat.mul_zero, Rat.zero_add]
      · simp [source, target, basisVector, Rat.mul_zero, Rat.add_zero]
  have h := congrArg e.project.map decomposition
  rw [e.project.map_add, e.project.map_scale, e.project_basis_source, e.project_idempotent square] at h
  funext s
  have atS := congrFun h s
  change e.project (e.extend (e.restrict w)) s + w e.source * 0 = w s at atS
  change e.project (e.extend (e.restrict w)) s = w s
  simpa only [Rat.mul_zero, Rat.add_zero] using atS

def reduced : Linear e.Surviving := e.retraction.comp (d.comp e.inclusion)

theorem inclusion_chain (square : ∀ v, d (d v) = zero) (v : Cochain e.Surviving) :
    e.inclusion (e.reduced v) = d (e.inclusion v) := by
  change e.inclusion (e.retraction (d (e.project (e.extend v)))) = _
  rw [e.inclusion_retraction square, e.project_chain square, e.project_idempotent square]
  rfl

theorem retraction_chain (square : ∀ v, d (d v) = zero) (v : Cochain α) :
    e.retraction (d v) = e.reduced (e.retraction v) := by
  change e.restrict (e.project (d v)) = e.retraction (d (e.inclusion (e.retraction v)))
  rw [e.inclusion_retraction square, ← e.project_chain square]
  change _ = e.restrict (e.project (e.project (d v)))
  rw [e.project_idempotent square]

theorem reduced_square (square : ∀ v, d (d v) = zero) (v : Cochain e.Surviving) :
    e.reduced (e.reduced v) = zero := by
  change e.retraction (d (e.inclusion (e.reduced v))) = zero
  rw [e.inclusion_chain square, square, e.retraction.map_zero]

/-- Reinsert the canceled pivot pair into a contraction of the smaller
complex. -/
def restoreContraction (square : ∀ v, d (d v) = zero) (c : Contraction e.reduced) : Contraction d where
  homotopy := e.homotopy.plus (e.inclusion.comp (c.homotopy.comp e.retraction))
  project := e.inclusion.comp (c.project.comp e.retraction)
  cycle v := by
    change d (e.inclusion (c.project (e.retraction v))) = zero
    rw [← e.inclusion_chain square, c.cycle, e.inclusion.map_zero]
  boundary v := by
    change e.inclusion (c.project (e.retraction (d v))) = zero
    rw [e.retraction_chain square, c.boundary, e.inclusion.map_zero]
  project_idempotent v := by
    change e.inclusion (c.project (e.retraction (e.inclusion (c.project (e.retraction v))))) = _
    rw [e.retraction_inclusion square, c.project_idempotent]
    rfl
  identity v := by
    change add (add (d (add (e.homotopy v) (e.inclusion (c.homotopy (e.retraction v)))))
      (add (e.homotopy (d v)) (e.inclusion (c.homotopy (e.retraction (d v))))))
      (e.inclusion (c.project (e.retraction v))) = v
    rw [d.map_add, ← e.inclusion_chain square, e.retraction_chain square]
    have smaller := congrArg e.inclusion.map (c.identity (e.retraction v))
    rw [e.inclusion.map_add, e.inclusion.map_add, e.inclusion_retraction square, e.project_def] at smaller
    funext x
    have atX := congrFun smaller x
    unfold add sub at atX
    unfold add
    grind

end Pivot
end Jones.Khovanov.RationalFiltration
