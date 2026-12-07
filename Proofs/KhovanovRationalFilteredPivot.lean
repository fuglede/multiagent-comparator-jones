import Proofs.KhovanovGradedRationalContraction

/-! A least-weight pivot splits off a two-generator filtered complex.
The pivot homotopy may lower the filtration, but the splitting maps preserve it. -/

namespace Jones.Khovanov.RationalFiltration

variable {α β γ : Type}

/-- A linear map sends filtration p into filtration p plus the stated shift. -/
def RaisesBy (source : α → Int) (target : β → Int) (shift : Int) (f : Linear α β) : Prop :=
  ∀ p v, Filtered source p v → Filtered target (p + shift) (f v)

namespace RaisesBy

theorem comp {source : α → Int} {middle : β → Int} {target : γ → Int}
    {f : Linear β γ} {g : Linear α β} {a b : Int}
    (hf : RaisesBy middle target b f) (hg : RaisesBy source middle a g) :
    RaisesBy source target (a + b) (f.comp g) := by
  intro p v hv
  change Filtered target (p + (a + b)) (f (g v))
  rw [← Int.add_assoc]
  exact hf (p + a) (g v) (hg p v hv)

theorem minus {source : α → Int} {target : β → Int} {f g : Linear α β} {a : Int}
    (hf : RaisesBy source target a f) (hg : RaisesBy source target a g) :
    RaisesBy source target a (f.minus g) := by
  intro p v hv t ht
  change f v t - g v t = 0
  rw [hf p v hv t ht, hg p v hv t ht, Rat.sub_self]

end RaisesBy

theorem sum_rat_eq_zero_of_terms {ι : Type} (ls : List ι) (f : ι → Rat) (vanish : ∀ i ∈ ls, f i = 0) :
    (ls.map f).sum = 0 := by
  induction ls with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, List.sum_cons, vanish i List.mem_cons_self,
      ih (fun j hj => vanish j (List.mem_cons_of_mem _ hj)), Rat.zero_add]

theorem raisesBy_iff_columns [DecidableEq α] (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) {source : α → Int} {target : β → Int} {shift : Int} {f : Linear α β} :
    RaisesBy source target shift f ↔ ∀ s t, target t < source s + shift → f (basisVector s) t = 0 := by
  constructor
  · intro raises s t ht
    apply raises (source s) (basisVector s) _ t ht
    intro x hx
    have away : x ≠ s := fun same => by subst x; omega
    simp [basisVector, away]
  · intro columns p v hv t ht
    rw [f.by_columns basis complete nodup]
    apply sum_rat_eq_zero_of_terms
    intro s _
    by_cases below : source s < p
    · rw [hv s below, Rat.zero_mul]
    · rw [columns s t (by omega), Rat.mul_zero]

/-- A nonzero differential with zero diagonal has a pivot whose weight
gap is least among all nonzero entries. The bound holds on all cochains. -/
theorem exists_least_pivot [DecidableEq α] (basis : List α) (complete : ∀ x, x ∈ basis)
    (nodup : basis.Nodup) (weight : α → Int) (d : Linear α)
    (diagonalZero : ∀ s, d (basisVector s) s = 0) (nonzero : ∃ v, d v ≠ zero) :
    ∃ e : Pivot d, RaisesBy weight weight (weight e.target - weight e.source) d := by
  classical
  let gaps := basis.flatMap fun s => basis.filterMap fun t =>
    if d (basisVector s) t = 0 then none else some (weight t - weight s)
  have gapsSpec (g : Int) :
      g ∈ gaps ↔ ∃ s t, d (basisVector s) t ≠ 0 ∧ g = weight t - weight s := by
    constructor
    · intro hg
      obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hg
      obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hs
      by_cases zeroEntry : d (basisVector s) t = 0
      · simp [zeroEntry] at ht
      · exact ⟨s, t, zeroEntry, by simpa [zeroEntry, eq_comm] using ht⟩
    · rintro ⟨s, t, h, rfl⟩
      exact List.mem_flatMap.mpr ⟨s, complete s, List.mem_filterMap.mpr ⟨t, complete t, by simp [h]⟩⟩
  have someEntry : ∃ s t, d (basisVector s) t ≠ 0 := by
    obtain ⟨v, hv⟩ := nonzero
    apply Classical.byContradiction
    intro none
    apply hv
    funext t
    rw [d.by_columns basis complete nodup]
    apply sum_rat_eq_zero_of_terms
    intro s _
    have entry : d (basisVector s) t = 0 :=
      Classical.byContradiction (fun h => none ⟨s,t,h⟩)
    rw [entry, Rat.mul_zero]
  obtain ⟨s, t, h⟩ := someEntry
  have member : weight t - weight s ∈ gaps := (gapsSpec _).mpr ⟨s,t,h,rfl⟩
  have isSome := List.isSome_min?_of_mem member
  cases minGap : gaps.min? with
  | none => simp [minGap] at isSome
  | some g =>
    obtain ⟨u, v, h, gap⟩ := (gapsSpec g).mp (List.min?_mem minGap)
    have distinct : u ≠ v := fun eq => h (eq ▸ diagonalZero u)
    let e : Pivot d := ⟨u,v,distinct,h⟩
    refine ⟨e, (raisesBy_iff_columns basis complete nodup).mpr ?_⟩
    intro x y below
    apply Classical.byContradiction
    intro nonzeroEntry
    have minimum := (List.min?_eq_some_iff.mp minGap).2 _ ((gapsSpec _).mpr ⟨x,y,nonzeroEntry,rfl⟩)
    change weight y < weight x + (weight v - weight u) at below
    omega

namespace Pivot

variable [DecidableEq α] {d : Linear α} (e : Pivot d)

/-- The pivot pair in source-target order. -/
def pairWeight (weight : α → Int) : Bool → Int
  | false => weight e.source
  | true => weight e.target

def pairDifferential : Linear Bool where
  map v
    | false => 0
    | true => v false * e.entry
  map_add u v := by
    funext t
    cases t
    · exact (Rat.zero_add 0).symm
    · exact Rat.add_mul _ _ _
  map_scale a v := by
    funext t
    cases t
    · exact (Rat.mul_zero a).symm
    · exact Rat.mul_assoc _ _ _

/-- Coordinates of the pivot component of a cochain. -/
def readPair : Linear α Bool where
  map v
    | false => d v e.target / e.entry
    | true => v e.target
  map_add u v := by
    funext t
    cases t
    · change d (add u v) e.target / e.entry = d u e.target / e.entry + d v e.target / e.entry
      rw [d.map_add]
      exact Rat.add_mul _ _ _
    · rfl
  map_scale a v := by
    funext t
    cases t
    · change d (scale a v) e.target / e.entry = a * (d v e.target / e.entry)
      rw [d.map_scale]
      exact Rat.mul_assoc _ _ _
    · rfl

/-- Include the pivot source and its normalized image into the original complex. -/
def writePair : Linear Bool α where
  map v := add (scale (v false) (basisVector e.source))
    (d (scale (v true / e.entry) (basisVector e.source)))
  map_add u v := by
    have divide : (u true + v true) / e.entry = u true / e.entry + v true / e.entry := Rat.add_mul _ _ _
    change add (scale (u false + v false) (basisVector e.source))
      (d (scale ((u true + v true) / e.entry) (basisVector e.source))) = _
    rw [divide, d.map_scale, d.map_scale, d.map_scale]
    funext t
    simp only [add, scale, Rat.add_mul]
    ac_rfl
  map_scale a v := by
    have divide : (a * v true) / e.entry = a * (v true / e.entry) := Rat.mul_assoc _ _ _
    change add (scale (a * v false) (basisVector e.source))
      (d (scale ((a * v true) / e.entry) (basisVector e.source))) = _
    rw [divide, d.map_scale, d.map_scale]
    funext t
    simp only [add, scale, Rat.mul_assoc, Rat.mul_add]

theorem readPair_chain (square : ∀ v, d (d v) = zero) (v : Cochain α) :
    e.readPair (d v) = e.pairDifferential (e.readPair v) := by
  funext t
  cases t
  · change d (d v) e.target / e.entry = 0
    rw [square, Rat.div_def]
    exact Rat.zero_mul _
  · exact (Rat.div_mul_cancel e.nonzero).symm

theorem writePair_chain (square : ∀ v, d (d v) = zero) (v : Cochain Bool) :
    e.writePair (e.pairDifferential v) = d (e.writePair v) := by
  have div : v false * e.entry / e.entry = v false := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel e.entry (show e.entry ≠ 0 from e.nonzero), Rat.mul_one]
  change add (scale 0 (basisVector e.source)) (d (scale (v false * e.entry / e.entry) (basisVector e.source))) =
    d (add (scale (v false) (basisVector e.source)) (d (scale (v true / e.entry) (basisVector e.source))))
  rw [div, d.map_add, square, add_zero]
  funext t
  simp [add, scale, Rat.zero_mul, Rat.zero_add]

theorem readPair_writePair (square : ∀ v, d (d v) = zero) (v : Cochain Bool) :
    e.readPair (e.writePair v) = v := by
  funext t
  cases t
  · change d (add (scale (v false) (basisVector e.source))
      (d (scale (v true / e.entry) (basisVector e.source)))) e.target / e.entry = v false
    rw [d.map_add, square, add_zero, d.map_scale]
    change v false * e.entry / e.entry = v false
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel e.entry (show e.entry ≠ 0 from e.nonzero), Rat.mul_one]
  · change add (scale (v false) (basisVector e.source))
      (d (scale (v true / e.entry) (basisVector e.source))) e.target = v true
    rw [d.map_scale]
    change v false * basisVector e.source e.target + (v true / e.entry) * e.entry = v true
    rw [Rat.div_mul_cancel (show e.entry ≠ 0 from e.nonzero)]
    simp [basisVector, e.distinct.symm, Rat.mul_zero, Rat.zero_add]

theorem readPair_inclusion (square : ∀ v, d (d v) = zero) (v : Cochain e.Surviving) :
    e.readPair (e.inclusion v) = zero := by
  funext t
  cases t
  · change d (e.project (e.extend v)) e.target / e.entry = 0
    rw [← e.project_chain square, e.project_target, Rat.div_def, Rat.zero_mul]
  · exact e.project_target (e.extend v)

theorem retraction_writePair (square : ∀ v, d (d v) = zero) (v : Cochain Bool) :
    e.retraction (e.writePair v) = zero := by
  change e.restrict (e.project (add (scale (v false) (basisVector e.source))
    (d (scale (v true / e.entry) (basisVector e.source))))) = zero
  rw [e.project.map_add, e.project_chain square, e.project.map_scale, e.project.map_scale,
    e.project_basis_source]
  have scaleZero (a : Rat) : scale a (zero : Cochain α) = zero :=
    funext (fun _ => Rat.mul_zero _)
  rw [scaleZero, scaleZero, d.map_zero, add_zero, e.restrict.map_zero]

theorem split_identity (square : ∀ v, d (d v) = zero) (v : Cochain α) :
    add (e.inclusion (e.retraction v)) (e.writePair (e.readPair v)) = v := by
  rw [e.inclusion_retraction square, e.project_def]
  funext t
  change v t - d (e.homotopy v) t - e.homotopy (d v) t +
    (e.homotopy (d v) t + d (e.homotopy v) t) = v t
  rw [← Rat.add_assoc, Rat.sub_add_cancel, Rat.sub_add_cancel]

variable {weight : α → Int}

/-- The drop from target to source is the largest possible loss in the pivot homotopy. -/
theorem homotopy_raisesBy :
    RaisesBy weight weight (-(weight e.target - weight e.source)) e.homotopy := by
  intro p v hv t below
  change (v e.target / e.entry) * basisVector e.source t = 0
  by_cases same : t = e.source
  · subst t
    rw [hv e.target (by omega), Rat.div_def, Rat.zero_mul, Rat.zero_mul]
  · simp [basisVector, same, Rat.mul_zero]

variable (least : RaisesBy weight weight (weight e.target - weight e.source) d)

include least

theorem project_preserves : Preserves weight e.project := by
  have dh := least.comp (e.homotopy_raisesBy (weight := weight))
  have hd := (e.homotopy_raisesBy (weight := weight)).comp least
  have idPreserves : RaisesBy weight weight 0 (Linear.identity α) := by
    intro p v hv
    change Filtered weight (p + 0) v
    simpa only [Int.add_zero] using hv
  have cancel : weight e.target - weight e.source + -(weight e.target - weight e.source) = 0 := by omega
  have cancel' : -(weight e.target - weight e.source) + (weight e.target - weight e.source) = 0 := by omega
  rw [cancel] at hd
  rw [cancel'] at dh
  have preserves := (idPreserves.minus dh).minus hd
  intro p v hv
  unfold project
  simpa only [Int.add_zero] using preserves p v hv

theorem inclusion_preserves : RaisesBy (weight ∘ Subtype.val) weight 0 e.inclusion := by
  intro p v hv
  rw [Int.add_zero]
  apply e.project_preserves least p (e.extend v)
  intro x below
  change (if h : x ≠ e.source ∧ x ≠ e.target then v ⟨x,h⟩ else 0) = 0
  split
  next h => exact hv ⟨x,h⟩ below
  next => rfl

theorem retraction_preserves : RaisesBy weight (weight ∘ Subtype.val) 0 e.retraction := by
  intro p v hv t ht
  change weight t.val < p + 0 at ht
  exact e.project_preserves least p v hv t.val (by omega)

theorem reduced_raisesBy :
    RaisesBy (weight ∘ Subtype.val) (weight ∘ Subtype.val) (weight e.target - weight e.source) e.reduced := by
  have raises := (e.retraction_preserves least).comp (least.comp (e.inclusion_preserves least))
  change RaisesBy _ _ _ (e.retraction.comp (d.comp e.inclusion))
  simpa only [Int.zero_add, Int.add_zero] using raises

theorem readPair_preserves : RaisesBy weight (e.pairWeight weight) 0 e.readPair := by
  intro p v hv t below
  rw [Int.add_zero] at below
  cases t
  · change d v e.target / e.entry = 0
    have grade : weight e.target < p + (weight e.target - weight e.source) := by
      change weight e.source < p at below
      omega
    rw [least p v hv e.target grade, Rat.div_def, Rat.zero_mul]
  · exact hv e.target below

theorem writePair_preserves : RaisesBy (e.pairWeight weight) weight 0 e.writePair := by
  intro p v hv t below
  rw [Int.add_zero] at below
  have first : scale (v false) (basisVector e.source) t = 0 := by
    by_cases same : t = e.source
    · subst t
      simp [scale, hv false below, Rat.zero_mul]
    · simp [scale, basisVector, same, Rat.mul_zero]
  have sourceSupported : Filtered weight (p - (weight e.target - weight e.source))
      (scale (v true / e.entry) (basisVector e.source)) := by
    intro x hx
    by_cases same : x = e.source
    · subst x
      have targetBelow : e.pairWeight weight true < p := by
        change weight e.target < p
        omega
      simp [scale, hv true targetBelow, Rat.div_def, Rat.zero_mul]
    · simp [scale, basisVector, same, Rat.mul_zero]
  have second := least _ _ sourceSupported t (by omega)
  change scale (v false) (basisVector e.source) t +
    d (scale (v true / e.entry) (basisVector e.source)) t = 0
  rw [first, second, Rat.zero_add]

end Pivot

end Jones.Khovanov.RationalFiltration
