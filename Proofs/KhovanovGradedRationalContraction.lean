import Proofs.KhovanovRationalPivot

/-! Homogeneous rational pivot cancellation yields a contraction that
respects the filtration of the leading differential. -/

namespace Jones.Khovanov.RationalFiltration

variable {α β γ : Type}

/-- A graded map carries any union of grading levels into the
corresponding union of output levels. -/
def Graded (source : α → Int) (target : β → Int) (f : Linear α β) : Prop :=
  ∀ (levels : Int → Prop) (v : Cochain α), (∀ x, ¬ levels (source x) → v x = 0) →
    ∀ x, ¬ levels (target x) → f v x = 0

theorem Graded.preserves {grade : α → Int} {f : Linear α} (graded : Graded grade grade f) :
    Preserves grade f := by
  intro p v hv x hx
  exact graded (fun j => p ≤ j) v (fun y below => hv y (Int.lt_of_not_ge below)) x (Int.not_le.mpr hx)

theorem Graded.comp {source : α → Int} {middle : β → Int} {target : γ → Int}
    {f : Linear β γ} {g : Linear α β} (hf : Graded middle target f) (hg : Graded source middle g) :
    Graded source target (f.comp g) := fun levels v hv => hf levels (g v) (hg levels v hv)

theorem Graded.plus {source : α → Int} {target : β → Int} {f g : Linear α β}
    (hf : Graded source target f) (hg : Graded source target g) : Graded source target (f.plus g) := by
  intro levels v hv x hx
  change f v x + g v x = 0
  rw [hf levels v hv x hx, hg levels v hv x hx, Rat.zero_add]

theorem Graded.minus {source : α → Int} {target : β → Int} {f g : Linear α β}
    (hf : Graded source target f) (hg : Graded source target g) : Graded source target (f.minus g) := by
  intro levels v hv x hx
  change f v x - g v x = 0
  rw [hf levels v hv x hx, hg levels v hv x hx, Rat.sub_self]

section Basis

variable [DecidableEq α]

private theorem sum_basis_absent (nodes : List α) (v : Cochain α) (x : α) (absent : x ∉ nodes) :
    (nodes.map fun s => v s * basisVector s x).sum = 0 := by
  induction nodes with
  | nil => rfl
  | cons s rest ih =>
    have ne : x ≠ s := fun eq => absent (List.mem_cons.mpr (.inl eq))
    have tail : x ∉ rest := fun h => absent (List.mem_cons.mpr (.inr h))
    rw [List.map_cons, List.sum_cons, ih tail]
    simp [basisVector, ne, Rat.mul_zero, Rat.zero_add]

private theorem sum_basis (nodes : List α) (nodup : nodes.Nodup) (v : Cochain α) (x : α)
    (member : x ∈ nodes) : (nodes.map fun s => v s * basisVector s x).sum = v x := by
  induction nodes with
  | nil => cases member
  | cons s rest ih =>
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp nodup
    by_cases eq : x = s
    · subst x
      rw [List.map_cons, List.sum_cons, sum_basis_absent rest v s absent]
      simp [basisVector, Rat.mul_one, Rat.add_zero]
    · have tail : x ∈ rest := (List.mem_cons.mp member).resolve_left eq
      rw [List.map_cons, List.sum_cons, ih distinct tail]
      simp [basisVector, Rat.mul_zero, Rat.zero_add, eq]

theorem Linear.by_columns (d : Linear α β) (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) (v : Cochain α) :
    d v = fun t => (basis.map fun s => v s * d (basisVector s) t).sum := by
  have expand : (fun t => (basis.map fun s => v s * basisVector s t).sum) = v :=
    funext (fun t => sum_basis basis nodup v t (complete t))
  exact (congrArg d.map expand).symm.trans (d.map_sum basis basisVector v)

private theorem differential_zero_of_no_pivot (d : Linear α) (square : ∀ v, d (d v) = zero)
    (basis : List α) (complete : ∀ x, x ∈ basis) (nodup : basis.Nodup)
    (none : ¬ Nonempty (Pivot d)) (v : Cochain α) : d v = zero := by
  have away (s t : α) (ne : s ≠ t) : d (basisVector s) t = 0 :=
    Classical.byContradiction (fun h => none ⟨⟨s,t,ne,h⟩⟩)
  have diagonal (v : Cochain α) (t : α) : d v t = v t * d (basisVector t) t := by
    rw [d.by_columns basis complete nodup]
    rw [← sum_basis basis nodup (fun s => v s * d (basisVector s) t) t (complete t)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    by_cases eq : s = t
    · subst s
      simp [basisVector, Rat.mul_one]
    · simp [basisVector, Ne.symm eq, away s t eq, Rat.mul_zero]
  funext t
  have atT := congrFun (square (basisVector t)) t
  rw [diagonal, diagonal (basisVector t)] at atT
  have h : d (basisVector t) t * d (basisVector t) t = 0 := by
    simpa [basisVector, Rat.one_mul, zero] using atT
  rw [diagonal, (Rat.mul_eq_zero.mp h).elim id id, Rat.mul_zero]
  rfl

namespace Pivot

variable {d : Linear α} (e : Pivot d) (grade : α → Int)

private theorem same_degree (graded : Graded grade grade d) : grade e.source = grade e.target := by
  apply Classical.byContradiction
  intro different
  have zero := graded (· = grade e.source) (basisVector e.source) (fun x h => by
    have ne : x ≠ e.source := fun eq => h (congrArg grade eq)
    simp [basisVector, ne]) e.target (fun eq => different eq.symm)
  exact e.nonzero zero

theorem homotopy_graded (graded : Graded grade grade d) : Graded grade grade e.homotopy := by
  intro levels v hv x hx
  change (v e.target / d (basisVector e.source) e.target) * basisVector e.source x = 0
  by_cases eq : x = e.source
  · subst x
    have away : ¬ levels (grade e.target) := fun h => hx (by rwa [e.same_degree grade graded])
    rw [hv e.target away, Rat.div_def, Rat.zero_mul, Rat.zero_mul]
  · simp [basisVector, eq, Rat.mul_zero]

theorem project_graded (graded : Graded grade grade d) : Graded grade grade e.project :=
  Graded.minus (Graded.minus (fun _ _ h => h) (graded.comp (e.homotopy_graded grade graded)))
    ((e.homotopy_graded grade graded).comp graded)

private theorem extend_graded : Graded (grade ∘ Subtype.val) grade e.extend := by
  intro levels v hv x hx
  change (if h : x ≠ e.source ∧ x ≠ e.target then v ⟨x,h⟩ else 0) = 0
  by_cases h : x ≠ e.source ∧ x ≠ e.target
  · rw [dite_eq_left h]
    exact hv ⟨x,h⟩ hx
  · rw [dite_eq_right h]

private theorem restrict_graded : Graded grade (grade ∘ Subtype.val) e.restrict :=
  fun _ _ hv x h => hv x.val h

theorem inclusion_graded (graded : Graded grade grade d) : Graded (grade ∘ Subtype.val) grade e.inclusion :=
  (e.project_graded grade graded).comp (e.extend_graded grade)

theorem retraction_graded (graded : Graded grade grade d) : Graded grade (grade ∘ Subtype.val) e.retraction :=
  (e.restrict_graded grade).comp (e.project_graded grade graded)

theorem reduced_graded (graded : Graded grade grade d) :
    Graded (grade ∘ Subtype.val) (grade ∘ Subtype.val) e.reduced :=
  (e.retraction_graded grade graded).comp (graded.comp (e.inclusion_graded grade graded))

theorem restoreContraction_graded (square : ∀ v, d (d v) = zero) (graded : Graded grade grade d)
    (c : Contraction e.reduced) (contracted : Graded (grade ∘ Subtype.val) (grade ∘ Subtype.val) c.homotopy) :
    Graded grade grade (e.restoreContraction square c).homotopy :=
  (e.homotopy_graded grade graded).plus
    ((e.inclusion_graded grade graded).comp (contracted.comp (e.retraction_graded grade graded)))

private def remainingFilter (basis : List α) : List α :=
  basis.filter fun s => decide (s ≠ e.source ∧ s ≠ e.target)

/-- List the finite basis after removing the pivot source and target. -/
def remaining (basis : List α) : List e.Surviving :=
  (e.remainingFilter basis).pmap (fun s h => ⟨s,h⟩) (fun _ hs => of_decide_eq_true (List.mem_filter.mp hs).2)

theorem mem_remaining (basis : List α) (complete : ∀ x, x ∈ basis) (x : e.Surviving) :
    x ∈ e.remaining basis := by
  apply List.mem_pmap.mpr
  exact ⟨x.val, List.mem_filter.mpr ⟨complete x.val, decide_eq_true x.property⟩, Subtype.ext rfl⟩

theorem remaining_nodup (basis : List α) (nodup : basis.Nodup) : (e.remaining basis).Nodup := by
  have original : (e.remainingFilter basis).Nodup := nodup.filter _
  have same : (e.remaining basis).map Subtype.val = e.remainingFilter basis := by
    simp [remaining, List.map_pmap]
  have pairwise := List.pairwise_map.mp (same ▸ (show (e.remainingFilter basis).Nodup from original))
  exact pairwise.imp (fun ne eq => ne (congrArg Subtype.val eq))

/-- The basis is the pivot pair together with the surviving list. -/
theorem remaining_perm (basis : List α) (complete : ∀ x, x ∈ basis) (nodup : basis.Nodup) :
    basis.Perm (e.source :: e.target :: (e.remaining basis).map Subtype.val) := by
  letI : BEq α := instBEqOfDecidableEq
  have target : e.target ∈ basis.erase e.source :=
    nodup.mem_erase_iff.mpr ⟨e.distinct.symm, complete e.target⟩
  have perm := (List.perm_cons_erase (complete e.source)).trans
    ((List.perm_cons_erase target).cons e.source)
  have read : (e.remaining basis).map Subtype.val = (basis.erase e.source).erase e.target := by
    rw [show (e.remaining basis).map Subtype.val = e.remainingFilter basis by simp [remaining, List.map_pmap]]
    rw [(nodup.erase e.source).erase_eq_filter, nodup.erase_eq_filter, List.filter_filter]
    unfold remainingFilter
    apply List.filter_congr
    intro x _
    by_cases atSource : x = e.source <;> by_cases atTarget : x = e.target <;> simp [atSource, atTarget]
  rw [read]
  exact perm

theorem remaining_length (basis : List α) (complete : ∀ x, x ∈ basis) (nodup : basis.Nodup) :
    (e.remaining basis).length + 2 = basis.length := by
  letI : BEq α := instBEqOfDecidableEq
  have countBoth (nodes : List α) :
      (e.remainingFilter nodes).length + nodes.count e.source + nodes.count e.target = nodes.length := by
    induction nodes with
    | nil => rfl
    | cons a rest ih =>
      by_cases source : a = e.source
      · subst a
        simp [remainingFilter, e.distinct] at ih ⊢
        omega
      · by_cases target : a = e.target
        · subst a
          simp [remainingFilter, e.distinct.symm] at ih ⊢
          omega
        · simp [remainingFilter, source, target] at ih ⊢
          omega
  have length := countBoth basis
  rw [nodup.count_of_mem (complete e.source), nodup.count_of_mem (complete e.target)] at length
  simpa only [remaining, List.length_pmap, Nat.add_assoc] using length

theorem remaining_smaller (basis : List α) (complete : ∀ x, x ∈ basis) :
    (e.remaining basis).length < basis.length := by
  have sublist : (e.remainingFilter basis).Sublist basis := List.filter_sublist
  have less := sublist.length_le
  have removed : e.source ∉ e.remainingFilter basis := by simp [remainingFilter]
  have different : (e.remainingFilter basis).length ≠ basis.length := fun eq =>
    removed ((sublist.eq_of_length eq).symm ▸ complete e.source)
  unfold remaining
  rw [List.length_pmap]
  omega

end Pivot
end Basis

/-- A square-zero graded endomorphism of a finite rational cochain
space admits a grading-preserving contraction. -/
theorem exists_graded_contraction [DecidableEq α] (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) (grade : α → Int) (d : Linear α) (square : ∀ v, d (d v) = zero)
    (graded : Graded grade grade d) : ∃ c : Contraction d, Graded grade grade c.homotopy := by
  classical
  have construct (bound : Nat) : ∀ {β : Type} [DecidableEq β] (nodes : List β), nodes.length ≤ bound →
      (∀ x, x ∈ nodes) → nodes.Nodup → ∀ (degree : β → Int) (d : Linear β),
      (∀ v, d (d v) = zero) → Graded degree degree d → ∃ c : Contraction d, Graded degree degree c.homotopy := by
    induction bound using Nat.strongRecOn with
    | ind bound ih =>
      intro β dec nodes length all nd degree d square graded
      by_cases existsPivot : Nonempty (Pivot d)
      · let e := Classical.choice existsPivot
        let next := e.remaining nodes
        have smaller : next.length < bound := Nat.lt_of_lt_of_le (e.remaining_smaller nodes all) length
        obtain ⟨c, gradedC⟩ := ih next.length smaller next (Nat.le_refl _) (e.mem_remaining nodes all)
          (e.remaining_nodup nodes nd) (degree ∘ Subtype.val) e.reduced (e.reduced_square square)
          (e.reduced_graded degree graded)
        exact ⟨e.restoreContraction square c, e.restoreContraction_graded degree square graded c gradedC⟩
      · have null := differential_zero_of_no_pivot d square nodes all nd existsPivot
        refine ⟨{
          homotopy := Linear.null β
          project := Linear.identity β
          cycle := null
          boundary := null
          project_idempotent := fun _ => rfl
          identity := fun v => ?_ }, fun _ _ _ _ _ => rfl⟩
        rw [null]
        funext x
        change (0 : Rat) + 0 + v x = v x
        simp [Rat.zero_add]
  exact construct basis.length basis (Nat.le_refl _) complete nodup grade d square graded

end Jones.Khovanov.RationalFiltration
