import Proofs.KhovanovRationalFilteredSlices

/-! Terminating least-gap pivot decomposition of a finite rational
differential with a homological grading and a preserved filtration. -/

namespace Jones.Khovanov.RationalFiltration

variable {α β γ : Type}

/-- The target level is the source level plus the specified shift. -/
def GradedStep (source : α → Int) (target : β → Int) (shift : Int) (f : Linear α β) : Prop :=
  Graded (fun t => source t + shift) target f

namespace GradedStep

theorem comp {source : α → Int} {middle : β → Int} {target : γ → Int}
    {f : Linear β γ} {g : Linear α β} {a b : Int}
    (hf : GradedStep middle target b f) (hg : GradedStep source middle a g) :
    GradedStep source target (a + b) (f.comp g) := by
  intro levels v hv x away
  apply hf levels (g v) _ x away
  intro y notLevel
  apply hg (fun level => levels (level + b)) v _ y notLevel
  intro z hz
  apply hv z
  simpa only [Int.add_assoc] using hz

theorem minus {source : α → Int} {target : β → Int} {a : Int} {f g : Linear α β}
    (hf : GradedStep source target a f) (hg : GradedStep source target a g) :
    GradedStep source target a (f.minus g) :=
  Graded.minus hf hg

theorem ofGraded {source : α → Int} {target : β → Int} {f : Linear α β}
    (hf : Graded source target f) : GradedStep source target 0 f := by
  intro levels v hv t ht
  exact hf levels v (fun s hs => hv s (by simpa only [Int.add_zero] using hs)) t ht

theorem column_eq_zero [DecidableEq α] {source : α → Int} {target : β → Int} {step : Int}
    {f : Linear α β} (graded : GradedStep source target step f) (s : α) (t : β)
    (away : target t ≠ source s + step) : f (basisVector s) t = 0 := by
  apply graded (· = source s + step) (basisVector s) _ t away
  intro u outside
  have ne : u ≠ s := fun eq => outside (by subst u; rfl)
  simp [basisVector, ne]

theorem ofColumns [DecidableEq α] (basis : List α) (complete : ∀ t, t ∈ basis)
    (nodup : basis.Nodup) {source : α → Int} {target : β → Int} {step : Int} {f : Linear α β}
    (columns : ∀ s t, target t ≠ source s + step → f (basisVector s) t = 0) :
    GradedStep source target step f := by
  intro levels v hv t ht
  rw [f.by_columns basis complete nodup]
  apply sum_rat_eq_zero_of_terms
  intro s _
  by_cases same : target t = source s + step
  · rw [hv s (by change ¬ levels (source s + step); rwa [← same]), Rat.zero_mul]
  · rw [columns s t same, Rat.mul_zero]

end GradedStep

namespace Pivot

variable [DecidableEq α] {d : Linear α} (e : Pivot d) {degree : α → Int}

theorem homotopy_gradedStep (graded : GradedStep degree degree 1 d) :
    GradedStep degree degree (-1) e.homotopy := by
  have step : degree e.target = degree e.source + 1 :=
    Classical.byContradiction (fun h => e.nonzero (graded.column_eq_zero e.source e.target h))
  intro levels v hv t away
  change (v e.target / e.entry) * basisVector e.source t = 0
  by_cases same : t = e.source
  · subst t
    have unchanged : degree e.target + (-1) = degree e.source := by omega
    rw [hv e.target (by change ¬ levels (degree e.target + (-1)); rwa [unchanged]), Rat.div_def, Rat.zero_mul, Rat.zero_mul]
  · simp [basisVector, same, Rat.mul_zero]

theorem project_gradedStep (graded : GradedStep degree degree 1 d) : GradedStep degree degree 0 e.project := by
  have dh := graded.comp (e.homotopy_gradedStep graded)
  have hd := (e.homotopy_gradedStep graded).comp graded
  have identity : GradedStep degree degree 0 (Linear.identity α) :=
    GradedStep.ofGraded (fun _ _ h => h)
  change GradedStep degree degree 0
    (((Linear.identity α).minus (d.comp e.homotopy)).minus (e.homotopy.comp d))
  exact (identity.minus dh).minus hd

private theorem extend_gradedStep : GradedStep (degree ∘ Subtype.val) degree 0 e.extend := by
  apply GradedStep.ofGraded
  intro levels v hv x hx
  change (if h : x ≠ e.source ∧ x ≠ e.target then v ⟨x,h⟩ else 0) = 0
  split
  next h => exact hv ⟨x,h⟩ hx
  next => rfl

theorem inclusion_gradedStep (graded : GradedStep degree degree 1 d) :
    GradedStep (degree ∘ Subtype.val) degree 0 e.inclusion :=
  (e.project_gradedStep graded).comp e.extend_gradedStep

theorem retraction_gradedStep (graded : GradedStep degree degree 1 d) :
    GradedStep degree (degree ∘ Subtype.val) 0 e.retraction :=
  (GradedStep.ofGraded (fun _ _ hv x h => hv x.val h)).comp (e.project_gradedStep graded)

theorem reduced_gradedStep (graded : GradedStep degree degree 1 d) :
    GradedStep (degree ∘ Subtype.val) (degree ∘ Subtype.val) 1 e.reduced :=
  (e.retraction_gradedStep graded).comp (graded.comp (e.inclusion_gradedStep graded))

end Pivot

/-- A finite sequence of filtration-preserving pivot splits. The final
coordinates have zero differential. Each removed pair has a nonnegative gap. -/
inductive FilteredDecomposition : {α : Type} → [DecidableEq α] → (α → Int) → Linear α → Type 1 where
  | zero {α : Type} [DecidableEq α] {weight : α → Int} {d : Linear α}
      (vanishes : ∀ v, d v = RationalFiltration.zero) : FilteredDecomposition weight d
  | pair {α : Type} [DecidableEq α] {weight : α → Int} {d : Linear α}
      (pivot : Pivot d)
      (least : RaisesBy weight weight (weight pivot.target - weight pivot.source) d)
      (ordered : weight pivot.source ≤ weight pivot.target)
      (remaining : FilteredDecomposition (weight ∘ Subtype.val) pivot.reduced) :
      FilteredDecomposition weight d

/-- Repeated minimum-gap splitting terminates on a finite basis and
preserves the homological grading at each step. -/
theorem exists_filteredDecomposition [DecidableEq α] (basis : List α)
    (complete : ∀ s, s ∈ basis) (nodup : basis.Nodup) (weight degree : α → Int) (d : Linear α)
    (square : ∀ v, d (d v) = zero) (graded : GradedStep degree degree 1 d)
    (filtered : RaisesBy weight weight 0 d) : Nonempty (FilteredDecomposition weight d) := by
  classical
  have construct (bound : Nat) : ∀ {β : Type} [DecidableEq β] (nodes : List β), nodes.length ≤ bound →
      (∀ s, s ∈ nodes) → nodes.Nodup → ∀ (w h : β → Int) (δ : Linear β),
      (∀ v, δ (δ v) = zero) → GradedStep h h 1 δ → RaisesBy w w 0 δ →
      Nonempty (FilteredDecomposition w δ) := by
    induction bound using Nat.strongRecOn with
    | ind bound ih =>
      intro β dec nodes length all nd w h δ sq gr filt
      by_cases null : ∀ v, δ v = zero
      · exact ⟨.zero null⟩
      · have someNonzero : ∃ v, δ v ≠ zero := by
          apply Classical.byContradiction
          intro none
          exact null (fun v => Classical.byContradiction (fun nonzero => none ⟨v,nonzero⟩))
        have diagonal (s : β) : δ (basisVector s) s = 0 :=
          gr.column_eq_zero s s (by omega)
        obtain ⟨e, least⟩ := exists_least_pivot nodes all nd w δ diagonal someNonzero
        have ordered : w e.source ≤ w e.target := by
          apply Int.le_of_not_gt
          intro below
          exact e.nonzero ((raisesBy_iff_columns nodes all nd).mp filt e.source e.target (by omega))
        have smaller := Nat.lt_of_lt_of_le (e.remaining_smaller nodes all) length
        have reducedFiltered : RaisesBy (w ∘ Subtype.val) (w ∘ Subtype.val) 0 e.reduced := by
          intro p v hv t ht
          apply e.reduced_raisesBy least p v hv t
          have nonnegative : 0 ≤ w e.target - w e.source := by omega
          omega
        obtain ⟨decomposition⟩ := ih (e.remaining nodes).length smaller (e.remaining nodes)
          (Nat.le_refl _) (e.mem_remaining nodes all) (e.remaining_nodup nodes nd)
          (w ∘ Subtype.val) (h ∘ Subtype.val) e.reduced (e.reduced_square sq)
          (e.reduced_gradedStep gr) reducedFiltered
        exact ⟨.pair e least ordered decomposition⟩
  exact construct basis.length basis (Nat.le_refl _) complete nodup weight degree d square graded filtered

end Jones.Khovanov.RationalFiltration
