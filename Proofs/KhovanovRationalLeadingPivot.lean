import Proofs.KhovanovRationalPivotSplitHomology

/-! Taking the weight-preserving part of the filtered rational
complex. A gap-zero pivot contracts in this specialization. -/

namespace Jones.Khovanov.RationalFiltration

open RationalHomology (Complex ChainMap)
open RationalBarNatan (ofLinear)

variable {α β γ : Type}

/-- Retain the coordinates at one specified weight. -/
def weightProjection (weight : α → Int) (p : Int) (v : Cochain α) : Cochain α :=
  fun s => if weight s = p then v s else 0

private theorem projection_filtered (weight : α → Int) (p : Int) (v : Cochain α) :
    Filtered weight p (weightProjection weight p v) := by
  intro t below
  exact ite_eq_right (by omega)

namespace RaisesBy

theorem agree_below {source : α → Int} {target : β → Int} {shift : Int} {f : Linear α β}
    (raises : RaisesBy source target shift f) (p : Int) {u v : Cochain α}
    (agrees : ∀ s, source s < p → u s = v s) (t : β) (below : target t < p + shift) :
    f u t = f v t := by
  have supported : Filtered source p (sub u v) := by
    intro s hs
    change u s - v s = 0
    rw [agrees s hs, Rat.sub_self]
  have zero := raises p (sub u v) supported t below
  rw [f.map_sub] at zero
  change f u t - f v t = 0 at zero
  exact Rat.sub_add_cancel.symm.trans (by rw [zero, Rat.zero_add])

theorem weaken {source : α → Int} {target : β → Int} {a b : Int} {f : Linear α β}
    (raises : RaisesBy source target b f) (le : a ≤ b) :
    RaisesBy source target a f :=
  fun p v supported t ht => raises p v supported t (by omega)

end RaisesBy

namespace Linear

/-- The part of a map preserving the weight. On a filtered map this
is the induced map after reducing the polynomial presentation mod H. -/
def leading (source : α → Int) (target : β → Int) (f : Linear α β) : Linear α β where
  map v t := f (weightProjection source (target t) v) t
  map_add u v := by
    funext t
    have project : weightProjection source (target t) (add u v) =
        add (weightProjection source (target t) u) (weightProjection source (target t) v) := by
      funext s
      by_cases same : source s = target t <;> simp [weightProjection, same, add, Rat.zero_add]
    change f (weightProjection source (target t) (add u v)) t =
      f (weightProjection source (target t) u) t + f (weightProjection source (target t) v) t
    rw [project, f.map_add]
    rfl
  map_scale a v := by
    funext t
    have project : weightProjection source (target t) (scale a v) =
        scale a (weightProjection source (target t) v) := by
      funext s
      by_cases same : source s = target t <;> simp [weightProjection, same, scale, Rat.mul_zero]
    change f (weightProjection source (target t) (scale a v)) t = a * f (weightProjection source (target t) v) t
    rw [project, f.map_scale]
    rfl

theorem leading_graded (source : α → Int) (target : β → Int) (f : Linear α β) :
    Graded source target (f.leading source target) := by
  intro levels v support t away
  have vanishes : weightProjection source (target t) v = zero := by
    funext s
    by_cases same : source s = target t
    · exact (ite_eq_left same).trans (support s (by rwa [same]))
    · exact ite_eq_right same
  change f (weightProjection source (target t) v) t = 0
  rw [vanishes, f.map_zero]
  rfl

theorem leading_respects_step {h : α → Int} {j : β → Int} {step : Int} {f : Linear α β}
    (source : α → Int) (target : β → Int) (graded : GradedStep h j step f) :
    GradedStep h j step (f.leading source target) := by
  intro levels v support t away
  apply graded levels (weightProjection source (target t) v) _ t away
  intro s hs
  simp [weightProjection, support s hs]

theorem leading_eq_of_graded {source : α → Int} {target : β → Int} {f : Linear α β}
    (graded : Graded source target f) (v : Cochain α) : f.leading source target v = f v := by
  funext t
  have supported (s : α) (h : ¬ source s ≠ target t) : sub (weightProjection source (target t) v) v s = 0 := by
    have eq := Classical.byContradiction h
    change (if source s = target t then v s else 0) - v s = 0
    rw [ite_eq_left eq, Rat.sub_self]
  have eq := graded (· ≠ target t) _ supported t (by simp)
  rw [f.map_sub] at eq
  change f.leading source target v t - f v t = 0 at eq
  exact Rat.sub_add_cancel.symm.trans (by rw [eq, Rat.zero_add])

theorem leading_eq_zero_of_raises {source : α → Int} {target : β → Int} {f : Linear α β}
    (raises : RaisesBy source target 1 f) (v : Cochain α) : f.leading source target v = zero := by
  funext t
  exact raises (target t) _ (projection_filtered _ _ _) t (by omega)

theorem leading_identity (weight : α → Int) (v : Cochain α) :
    (Linear.identity α).leading weight weight v = v := by
  funext t
  exact ite_eq_left rfl

theorem leading_comp {source : α → Int} {middle : β → Int} {target : γ → Int}
    {f : Linear β γ} {g : Linear α β} (ff : RaisesBy middle target 0 f) (gf : RaisesBy source middle 0 g)
    (v : Cochain α) :
    (f.comp g).leading source target v = f.leading middle target (g.leading source middle v) := by
  funext t
  let p := target t
  change f (g (weightProjection source p v)) t =
    f (weightProjection middle p (g.leading source middle v)) t
  apply ff.agree_below (p + 1) _ t (by omega)
  intro s hs
  by_cases same : middle s = p
  · rw [show weightProjection middle p (g.leading source middle v) s =
        g (weightProjection source (middle s) v) s from ite_eq_left same, same]
  · have below : middle s < p := by omega
    rw [gf p _ (projection_filtered _ _ _) s (by omega)]
    exact (ite_eq_right same).symm

theorem leading_square {weight : α → Int} {d : Linear α} (filtered : RaisesBy weight weight 0 d)
    (square : ∀ v, d (d v) = zero) (v : Cochain α) :
    d.leading weight weight (d.leading weight weight v) = zero := by
  rw [← Linear.leading_comp filtered filtered]
  funext t
  exact congrFun (square (weightProjection weight (weight t) v)) t

/-- Project to one degree before a homogeneous map, or to the shifted
degree afterwards. -/
theorem map_weightProjection {source : α → Int} {target : β → Int} {shift : Int} {f : Linear α β}
    (graded : GradedStep source target shift f) (p : Int) (v : Cochain α) :
    f (weightProjection source p v) = weightProjection target (p + shift) (f v) := by
  funext t
  by_cases same : target t = p + shift
  · rw [show weightProjection target (p + shift) (f v) t = f v t from ite_eq_left same]
    have agrees (s : α) (h : ¬ source s + shift ≠ p + shift) :
        sub (weightProjection source p v) v s = 0 := by
      have atP : source s = p := by omega
      change (if source s = p then v s else 0) - v s = 0
      rw [ite_eq_left atP, Rat.sub_self]
    have eq := graded (· ≠ p + shift) _ agrees t (by simp [same])
    rw [f.map_sub] at eq
    change f (weightProjection source p v) t - f v t = 0 at eq
    exact Rat.sub_add_cancel.symm.trans (by rw [eq, Rat.zero_add])
  · rw [show weightProjection target (p + shift) (f v) t = 0 from ite_eq_right same]
    apply graded (· = p + shift) _ _ t same
    intro s hs
    change source s + shift ≠ p + shift at hs
    exact ite_eq_right (by omega)


end Linear

/-- The constant polynomial coefficient of a filtered slice map is
its weight-preserving part applied to the original constant coefficient. -/
theorem FilteredSlices.map_coeff_zero {source : α → Int} {target : β → Int}
    (f : Linear α β) (filtered : RaisesBy source target 0 f) (v : FilteredSlices source) :
    (v.map f filtered).coeff 0 = f.leading source target (v.coeff 0) := by
  funext t
  change f (v.slice (target t - (0 : Nat))) t = f (weightProjection source (target t) (v.coeff 0)) t
  have noShift : target t - ((0 : Nat) : Int) = target t := by omega
  rw [noShift]
  apply filtered.agree_below (target t + 1) _ t (by omega)
  intro s below
  by_cases same : source s = target t
  · have read : v.coeff 0 s = v.slice (target t) s := by
      change v.slice (source s - (0 : Nat)) s = v.slice (target t) s
      rw [same, noShift]
    exact ((ite_eq_left same).trans read).symm
  · exact (v.supported (target t) s (by omega)).trans (ite_eq_right same).symm

/-- The leading specialization of a rational filtered differential. -/
abbrev leadingComplex (weight : α → Int) (d : Linear α)
    (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = zero) :=
  ofLinear (d.leading weight weight) (d.leading_square filtered square)

/-- Reducing a filtered chain map modulo H. -/
def leadingChainMap {source : α → Int} {target : β → Int} {d : Linear α} {e : Linear β}
    {df : RaisesBy source source 0 d} {ef : RaisesBy target target 0 e}
    {ds : ∀ v, d (d v) = zero} {es : ∀ v, e (e v) = zero}
    (f : Linear α β) (filtered : RaisesBy source target 0 f) (commutes : ∀ v, f (d v) = e (f v)) :
    ChainMap (leadingComplex source d df ds) (leadingComplex target e ef es) where
  map := f.leading source target
  map_combine u a v := by
    change Cochain α at u v
    change f.leading source target (sub u (scale a v)) =
      sub (f.leading source target u) (scale a (f.leading source target v))
    rw [Linear.map_sub, Linear.map_scale]
  commute v := by
    change Cochain α at v
    change f.leading source target (d.leading source source v) = e.leading target target (f.leading source target v)
    rw [← Linear.leading_comp filtered df, ← Linear.leading_comp ef filtered]
    funext t
    exact congrFun (commutes (weightProjection source (target t) v)) t

/-- The leading map preserves the two degrees whenever the filtered
map preserves homological degree. -/
theorem leading_bidegree {source : α → Int} {target : β → Int} {h : α → Int} {j : β → Int}
    {f : Linear α β} (graded : GradedStep h j 0 f) {deg : Int × Int} {v : Cochain α}
    (support : ∀ s, (h s, 2 * source s) ≠ deg → v s = 0) :
    ∀ t, (j t, 2 * target t) ≠ deg → f.leading source target v t = 0 := by
  intro t away
  by_cases same : j t = deg.1
  · have different : 2 * target t ≠ deg.2 := fun eq => away (Prod.ext same eq)
    exact f.leading_graded source target (fun w => 2 * w = deg.2) v
      (fun s hs => support s (fun eq => hs (congrArg Prod.snd eq))) t different
  · apply (f.leading_respects_step source target graded) (· = deg.1) v _ t same
    intro s hs
    apply support s
    intro eq
    apply hs
    change h s + 0 = deg.1
    rw [Int.add_zero]
    exact congrArg Prod.fst eq

namespace Pivot

variable [DecidableEq α] {d : Linear α} (e : Pivot d) {weight : α → Int}
variable (least : RaisesBy weight weight (weight e.target - weight e.source) d)
variable (ordered : weight e.source ≤ weight e.target)
variable (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = zero)

abbrev leadingRemainder := leadingComplex (weight ∘ Subtype.val) e.reduced
  (e.reduced_preserves least ordered) (e.reduced_square square)

def leadingInclusion :
    ChainMap (e.leadingRemainder least ordered square) (leadingComplex weight d filtered square) :=
  leadingChainMap e.inclusion (e.inclusion_preserves least) (e.inclusion_chain square)

def leadingRetraction :
    ChainMap (leadingComplex weight d filtered square) (e.leadingRemainder least ordered square) :=
  leadingChainMap e.retraction (e.retraction_preserves least) (e.retraction_chain square)

theorem leadingRetract_include (v : e.leadingRemainder least ordered square) :
    e.leadingRetraction least ordered filtered square (e.leadingInclusion least ordered filtered square v) = v := by
  change Cochain e.Surviving at v
  change e.retraction.leading weight (weight ∘ Subtype.val) (e.inclusion.leading (weight ∘ Subtype.val) weight v) = v
  rw [← Linear.leading_comp (e.retraction_preserves least) (e.inclusion_preserves least)]
  funext t
  change e.retraction (e.inclusion (weightProjection (weight ∘ Subtype.val) (weight t.val) v)) t = v t
  rw [e.retraction_inclusion square]
  exact ite_eq_left rfl

include filtered in
private theorem leading_project_def (same : weight e.source = weight e.target) (v : Cochain α) :
    e.project.leading weight weight v = sub (sub v (d.leading weight weight (e.homotopy.leading weight weight v)))
      (e.homotopy.leading weight weight (d.leading weight weight v)) := by
  have homotopyFiltered := e.homotopy_raisesBy (weight := weight)
  have noShift : -(weight e.target - weight e.source) = 0 := by omega
  rw [noShift] at homotopyFiltered
  rw [← Linear.leading_comp filtered homotopyFiltered, ← Linear.leading_comp homotopyFiltered filtered]
  funext t
  change e.project (weightProjection weight (weight t) v) t =
    v t - d (e.homotopy (weightProjection weight (weight t) v)) t -
      e.homotopy (d (weightProjection weight (weight t) v)) t
  rw [e.project_def]
  change ((if weight t = weight t then v t else 0) - _) - _ = _
  rw [ite_eq_left rfl]

/-- At gap zero, leading inclusion and retraction are inverse on homology. -/
theorem leadingInclude_retract_homology (same : weight e.source = weight e.target)
    (h : (leadingComplex weight d filtered square).Homology) :
    (e.leadingInclusion least ordered filtered square).homology
      ((e.leadingRetraction least ordered filtered square).homology h) = h := by
  let A := leadingComplex weight d filtered square
  let i := e.leadingInclusion least ordered filtered square
  let p := e.leadingRetraction least ordered filtered square
  refine Quotient.inductionOn h fun z => ?_
  change A.classOf (i.cycle (p.cycle z)) = A.classOf z
  symm
  apply (A.classOf_eq_iff _ _).mpr
  let u : Cochain α := z.val
  refine ⟨e.homotopy.leading weight weight u, ?_⟩
  have includes : i (p u) = e.project.leading weight weight u := by
    change e.inclusion.leading (weight ∘ Subtype.val) weight
      (e.retraction.leading weight (weight ∘ Subtype.val) u) = _
    rw [← Linear.leading_comp (e.inclusion_preserves least) (e.retraction_preserves least)]
    funext t
    exact congrFun (e.inclusion_retraction square (weightProjection weight (weight t) u)) t
  change d.leading weight weight (e.homotopy.leading weight weight u) = A.sub u (i (p u))
  rw [includes, e.leading_project_def filtered same]
  have closed : d.leading weight weight u = zero := z.property
  have subZero (v : Cochain α) : sub v zero = v := by
    funext t
    simp [sub, zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  let w := d.leading weight weight (e.homotopy.leading weight weight u)
  rw [closed, Linear.map_zero, subZero]
  have subEq : sub u w = A.sub u w := by
    funext t
    change u t - w t = u t - 1 * w t
    rw [Rat.one_mul]
  change w = A.sub u (sub u w)
  rw [subEq]
  exact (A.sub_sub_cancel u w).symm

end Pivot

end Jones.Khovanov.RationalFiltration
