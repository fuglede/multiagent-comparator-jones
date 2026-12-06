import Proofs.KhovanovRationalPivotSplitHomology
import Proofs.KhovanovRationalPivotEuler
import Proofs.KhovanovRationalHomogeneousBasis
import Proofs.KhovanovRationalBarNatanRank

/-! Assemble a finite filtered pivot decomposition into the free
and H-power cyclic summands of polynomial homology. -/

namespace Jones.Khovanov.RationalFiltration

open RationalHomology (HModuleCoordinates Complex HomogeneousHomologyBasis)

variable {α : Type} {weight : α → Int} {d : Linear α}

private theorem finite_weights (basis : List α) (weight : α → Int) :
    ∃ lower upper : Int, ∀ t ∈ basis, lower ≤ weight t ∧ weight t ≤ upper := by
  induction basis with
  | nil => exact ⟨0, 0, by simp⟩
  | cons a rest ih =>
    obtain ⟨lower, upper, bounds⟩ := ih
    refine ⟨min lower (weight a), max upper (weight a), fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | inRest
    · omega
    · obtain ⟨_, _⟩ := bounds t inRest
      omega

private def freeModuleRead {r : Nat} {basisIndex : Fin r → α} (v : FilteredSlices weight)
    (bounds : ∃ upper, ∀ t, weight t ≤ upper) :
    PolynomialSummands r (fun _ : Fin 0 => 0) where
  freeCoeff k i := v.coeff k (basisIndex i)
  torsionCoeff i := Fin.elim0 i
  freeFinite := by
    obtain ⟨cutoff, bounded⟩ := v.coeff_finite bounds
    exact ⟨cutoff, fun k hk i => congrFun (bounded k hk) (basisIndex i)⟩

/-- A zero differential leaves one free module generator per basis coordinate. -/
private def zeroHomologyCoordinates (basis : List α) (complete : ∀ t, t ∈ basis)
    (nodup : basis.Nodup) (filtered : RaisesBy weight weight 0 d)
    (square : ∀ v, d (d v) = zero) (vanishes : ∀ v, d v = zero) :
    HModuleCoordinates (FilteredSlices.complex weight d filtered square)
      (FilteredSlices.multiplicationH d filtered square)
      (PolynomialSummands basis.length (fun _ : Fin 0 => 0)) PolynomialSummands.subScaled PolynomialSummands.mulH := by
  let A := FilteredSlices.complex weight d filtered square
  let index (i : Fin basis.length) := basis[i]
  have index_injective : Function.Injective index := by
    intro i j same
    exact Fin.ext ((nodup.getElem_inj).mp same)
  have index_surjective : Function.Surjective index := by
    intro t
    obtain ⟨i, hi, ht⟩ := List.mem_iff_getElem.mp (complete t)
    exact ⟨⟨i,hi⟩, ht⟩
  have lowerBound : ∃ lower, ∀ t, lower ≤ weight t := by
    obtain ⟨lo, _, h⟩ := finite_weights basis weight
    exact ⟨lo, fun t => (h t (complete t)).1⟩
  have upperBound : ∃ upper, ∀ t, weight t ≤ upper := by
    obtain ⟨_, hi, h⟩ := finite_weights basis weight
    exact ⟨hi, fun t => (h t (complete t)).2⟩
  have dZero (v : A) : A.d v = A.zero :=
    FilteredSlices.ext (funext fun q => vanishes ((v : FilteredSlices weight).slice q))
  let read (cycle : A.Cycle) := freeModuleRead (basisIndex := index) cycle.val upperBound
  refine {
    read := Quotient.lift read (fun u v ⟨x, hx⟩ => ?_)
    injective := ?_
    surjective := ?_
    read_combine := ?_
    read_shift := ?_ }
  · rw [dZero x] at hx
    exact congrArg read (Subtype.ext ((A.sub_eq_zero_iff u.val v.val).mp hx.symm))
  · intro u v
    refine Quotient.inductionOn₂ u v fun x y h => ?_
    apply congrArg A.classOf
    apply Subtype.ext
    apply FilteredSlices.coeff_injective
    funext k t
    obtain ⟨i, rfl⟩ := index_surjective t
    exact congrFun (congrFun (congrArg PolynomialSummands.freeCoeff h) k) i
  · intro z
    let inverse (t : α) : Fin basis.length := Classical.choose (index_surjective t)
    have inverse_index (i : Fin basis.length) : inverse (index i) = i :=
      index_injective (Classical.choose_spec (index_surjective (index i)))
    let f (k : Nat) (t : α) := z.freeCoeff k (inverse t)
    have finite : ∃ cutoff, ∀ k ≥ cutoff, f k = zero := by
      obtain ⟨cutoff, h⟩ := z.freeFinite
      exact ⟨cutoff, fun k hk => funext (fun t => h k hk (inverse t))⟩
    let v := FilteredSlices.ofCoefficients weight f finite lowerBound
    refine ⟨A.classOf ⟨v,dZero v⟩, PolynomialSummands.ext ?_ ?_⟩
    · funext k i
      change v.coeff k (index i) = z.freeCoeff k i
      have read := FilteredSlices.coeff_ofCoefficients weight f finite lowerBound
      change v.coeff = f at read
      rw [read, show f k (index i) = z.freeCoeff k (inverse (index i)) from rfl, inverse_index]
    · funext i
      exact Fin.elim0 i
  · intro u a v
    refine Quotient.inductionOn₂ u v fun x y => ?_
    apply PolynomialSummands.ext
    · rfl
    · funext i
      exact Fin.elim0 i
  · intro u
    refine Quotient.inductionOn u fun x => ?_
    apply PolynomialSummands.ext
    · funext k i
      let v : FilteredSlices weight := x.val
      cases k with
      | zero => exact v.coeff_mulH_zero (index i)
      | succ k => exact v.coeff_mulH_succ k (index i)
    · funext i
      exact Fin.elim0 i

namespace Pivot

variable [DecidableEq α] (e : Pivot d)
variable (least : RaisesBy weight weight (weight e.target - weight e.source) d)
variable (ordered : weight e.source ≤ weight e.target)
variable (square : ∀ v, d (d v) = zero) (filtered : RaisesBy weight weight 0 d)

private def adjoinPair {r m : Nat} {powers : Fin m → Nat}
    (coords : HModuleCoordinates (e.remainderComplex least ordered square)
      (e.remainderMultiplicationH least ordered square) (PolynomialSummands r powers)
      PolynomialSummands.subScaled PolynomialSummands.mulH) :
    HModuleCoordinates (FilteredSlices.complex weight d filtered square)
      (FilteredSlices.multiplicationH d filtered square)
      (PolynomialSummands r (PolynomialSummands.prependPowers (e.gap weight) powers))
      PolynomialSummands.subScaled PolynomialSummands.mulH := by
  let s := e.splitHomologyCoordinates least ordered square filtered
  let p := e.pairHomologyCoordinates ordered
  let product (v : (e.remainderComplex least ordered square).Homology × (e.pairComplex ordered).Homology) :
      PolynomialSummands r powers × (Fin (e.gap weight) → Rat) := (coords.read v.1, p.read v.2)
  have inProduct : Function.Injective product := by
    intro u v h
    exact Prod.ext (coords.injective (congrArg Prod.fst h)) (p.injective (congrArg Prod.snd h))
  have ontoProduct : Function.Surjective product := by
    rintro ⟨c,f⟩
    obtain ⟨u, hu⟩ := coords.surjective c
    obtain ⟨v, hv⟩ := p.surjective f
    exact ⟨(u,v), Prod.ext hu hv⟩
  let s' := s.postcompose (W := PolynomialSummands r powers × (Fin (e.gap weight) → Rat)) product inProduct ontoProduct
    (combine' := fun u a v => (u.1.subScaled a v.1, fun k => u.2 k - a * v.2 k))
    (shift' := fun u => (u.1.mulH, PolynomialSummands.cyclicShift u.2))
    (fun u a v => Prod.ext (coords.read_combine u.1 a v.1) (funext fun k => p.read_combine u.2 a v.2 k))
    (fun u => Prod.ext (coords.read_shift u.1) (funext fun k => e.pairHomologyCoordinates_mulH ordered u.2 k))
  exact s'.postcompose (fun v => v.1.prepend v.2) (PolynomialSummands.prepend_injective _) (PolynomialSummands.prepend_surjective _)
    (fun u a v => PolynomialSummands.prepend_subScaled u.1 v.1 a u.2 v.2)
    (fun u => PolynomialSummands.prepend_mulH u.1 u.2)

private def discardUnitPair {r m : Nat} {powers : Fin m → Nat} (unit : e.gap weight = 0)
    (coords : HModuleCoordinates (e.remainderComplex least ordered square)
      (e.remainderMultiplicationH least ordered square) (PolynomialSummands r powers)
      PolynomialSummands.subScaled PolynomialSummands.mulH) :
    HModuleCoordinates (FilteredSlices.complex weight d filtered square)
      (FilteredSlices.multiplicationH d filtered square) (PolynomialSummands r powers)
      PolynomialSummands.subScaled PolynomialSummands.mulH := by
  let s := e.splitHomologyCoordinates least ordered square filtered
  let p := e.pairHomologyCoordinates ordered
  refine s.postcompose (fun v => coords.read v.1) ?_ ?_
    (fun u a v => coords.read_combine u.1 a v.1) (fun u => coords.read_shift u.1)
  · intro u v h
    apply Prod.ext (coords.injective h)
    apply p.injective
    funext k
    have := k.isLt
    omega
  · intro f
    obtain ⟨b,hb⟩ := coords.surjective f
    exact ⟨(b,(e.pairComplex ordered).zeroClass), hb⟩

end Pivot

private theorem independentCycles_of_zero (basis : List α) (nodup : basis.Nodup)
    (vanishes : ∀ v, d v = zero) :
    ∃ cycles : Fin basis.length → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles := by
  classical
  let cycles (i : Fin basis.length) := basisVector basis[i]
  refine ⟨cycles, fun i => vanishes (cycles i), fun c v relation => ?_⟩
  rw [vanishes] at relation
  funext i
  have coordinates := (Linear.identity (Fin basis.length)).by_columns (List.finRange basis.length)
    List.mem_finRange (List.nodup_finRange _) c
  have target := congrFun coordinates i
  change c i = ((List.finRange basis.length).map (fun j => c j * basisVector j i)).sum at target
  have atI := congrFun relation basis[i]
  change 0 = ((List.finRange basis.length).map (fun j => c j * basisVector basis[j] basis[i])).sum at atI
  rw [target, atI]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases same : i = j
  · subst j
    simp [basisVector]
  · have ne : basis[i] ≠ basis[j] := fun eq => same (Fin.ext (nodup.getElem_inj.mp eq))
    change c j * (if i = j then 1 else 0) = c j * (if basis[i] = basis[j] then 1 else 0)
    rw [ite_eq_right same, ite_eq_right ne]

private theorem Pivot.includeIndependentCycles [DecidableEq α] (e : Pivot d)
    (square : ∀ v, d (d v) = zero) {r : Nat} {cycles : Fin r → Cochain e.Surviving}
    (classes : IntegralRank.IndependentRationalCycles e.reduced.map cycles) :
    IntegralRank.IndependentRationalCycles d.map (fun i => e.inclusion (cycles i)) := by
  refine ⟨fun i => ?_, fun c v relation => ?_⟩
  · change d (e.inclusion (cycles i)) = zero
    rw [← e.inclusion_chain square, classes.1 i]
    exact e.inclusion.map_zero
  · have pushed := congrArg e.retraction.map relation
    change e.retraction (d v) = e.retraction (IntegralRank.rationalCombination (fun i => e.inclusion (cycles i)) c) at pushed
    rw [e.retraction_chain square, e.retraction.rationalCombination] at pushed
    have fixes : (fun i => e.retraction (e.inclusion (cycles i))) = cycles :=
      funext (fun i => e.retraction_inclusion square (cycles i))
    rw [fixes] at pushed
    exact classes.2 c (e.retraction v) pushed

namespace FilteredDecomposition

/-- A pivot decomposition gives the polynomial summands, homogeneous
leading homology, and filtration support of the homology at H = 1.
Unit pivots contract in the leading differential. Once a positive-gap
pivot is reached, the leading differential is zero and all remaining
bidegrees survive. At H = 1 every pivot contracts in the full complex. An upper
cut is acyclic exactly when every survivor is below the cut and
no positive-gap pair crosses it. -/
theorem homologyCoordinates_with_upper_cut [DecidableEq α] (decomposition : FilteredDecomposition weight d)
    (basis : List α) (complete : ∀ t, t ∈ basis) (nodup : basis.Nodup)
    (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = RationalFiltration.zero) :
    ∀ (degree : α → Int),
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : PolynomialPivotDegrees r powers),
      (GradedStep degree degree 1 d →
        (∀ q, rankEulerCoefficient (basis.map (fun s => (degree s, 2 * weight s))) q =
          rankEulerCoefficient grades.table q) ∧
        (RaisesBy weight weight 1 d → (basis.map (fun s => (degree s, 2 * weight s))).Perm grades.table) ∧
        Nonempty (HomogeneousHomologyBasis (leadingComplex weight d filtered square)
          (fun s => (degree s, 2 * weight s)) grades.table) ∧
        Nonempty (HomogeneousHomologyBasis (RationalBarNatan.ofLinear d square)
          (fun s => (degree s, 0)) (grades.free.map (fun q => (q.1, 0))))) ∧
      (∀ p, (RationalBarNatan.ofLinear d square).HasNonzeroClassAbove weight p ↔
        ∃ q ∈ grades.free, 2 * p ≤ q.2) ∧
      (∀ p, AcyclicAbove weight d p ↔
        (∀ q ∈ grades.free, q.2 < 2 * p) ∧
        ∀ i, (grades.source i).2 < 2 * p → (grades.target i).2 < 2 * p) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = basis.length % 2 ∧
      (∃ cycles : Fin r → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles) ∧
      Nonempty (HModuleCoordinates (FilteredSlices.complex weight d filtered square)
        (FilteredSlices.multiplicationH d filtered square) (PolynomialSummands r powers)
        PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  induction decomposition with
  | @zero β dec w δ vanishes =>
    intro degree
    let grades : PolynomialPivotDegrees basis.length (fun _ : Fin 0 => 0) :=
      ⟨basis.map (fun s => (degree s, 2 * w s)), List.length_map _, Fin.elim0⟩
    refine ⟨basis.length, 0, fun _ => 0, grades, ?_, ?_, ?_, Fin.elim0, rfl, independentCycles_of_zero basis nodup vanishes,
      ⟨zeroHomologyCoordinates basis complete nodup filtered square vanishes⟩⟩
    · intro _
      have perm : (basis.map (fun s => (degree s, 2 * w s))).Perm grades.table := by
        simp [grades, PolynomialPivotDegrees.table]
      have leadingZero (v : Cochain β) : δ.leading w w v = RationalFiltration.zero := by
        funext t
        exact congrFun (vanishes (weightProjection w (w t) v)) t
      refine ⟨rankEuler_perm perm, fun _ => perm, ⟨?_⟩, ⟨?_⟩⟩
      · exact (HomogeneousHomologyBasis.ofZero _ _ leadingZero _ basis complete nodup).permuteTable perm
      · apply (HomogeneousHomologyBasis.ofZero _ _ vanishes (fun s => (degree s, 0)) basis complete nodup).permuteTable
        simp [grades, List.map_map, Function.comp_def]
    · intro p
      rw [Linear.hasNonzeroClassAbove_of_zero δ square vanishes]
      constructor
      · rintro ⟨s,hs⟩
        exact ⟨(degree s, 2 * w s), List.mem_map_of_mem (complete s), by change 2 * p ≤ 2 * w s; omega⟩
      · rintro ⟨q,hq,above⟩
        obtain ⟨s,_,rfl⟩ := List.mem_map.mp (show q ∈ basis.map (fun s => (degree s, 2 * w s)) from hq)
        exact ⟨s, by change 2 * p ≤ 2 * w s at above; omega⟩
    · intro p
      constructor
      · intro acyclic
        refine ⟨?_,fun i => Fin.elim0 i⟩
        intro q hq
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp (show q ∈ basis.map (fun s => (degree s, 2 * w s)) from hq)
        change 2 * w t < 2 * p
        apply Classical.byContradiction
        intro high
        have supported : Filtered w p (basisVector t) := by
          intro s hs
          exact ite_eq_right (fun same => by subst s; omega)
        obtain ⟨v,_,eq⟩ := acyclic _ supported (vanishes _)
        have impossible := congrFun ((vanishes v).symm.trans eq) t
        simp [basisVector,RationalFiltration.zero] at impossible
      · rintro ⟨survivors,_⟩ z high _
        refine ⟨RationalFiltration.zero,fun _ _ => rfl,(vanishes RationalFiltration.zero).trans ?_⟩
        funext t
        have below := survivors (degree t, 2 * w t) (List.mem_map_of_mem (complete t))
        exact (high t (by change 2 * w t < 2 * p at below; omega)).symm
  | @pair β dec w δ e least ordered next ih =>
    intro degree
    obtain ⟨r,m,powers,grades,remainderGrading,remainderFiltration,remainderCut,positive,parity,⟨cycles,independent⟩,⟨coords⟩⟩ :=
      ih (e.remaining basis) (e.mem_remaining basis complete) (e.remaining_nodup basis nodup)
        (e.reduced_preserves least ordered) (e.reduced_square square) (degree ∘ Subtype.val)
    let source := (degree e.source, 2 * w e.source)
    let dest := (source.1 + 1, source.2 + 2 * (e.gap w : Int))
    have destEq (graded : GradedStep degree degree 1 δ) : (degree e.target, 2 * w e.target) = dest := by
      apply Prod.ext
      · change degree e.target = degree e.source + 1
        exact Classical.byContradiction (fun h => e.nonzero (graded.column_eq_zero e.source e.target h))
      · change 2 * w e.target = 2 * w e.source + 2 * ((w e.target - w e.source).toNat : Int)
        omega
    have eulerSplit (graded : GradedStep degree degree 1 δ) (q : Int) :
        rankEulerCoefficient (basis.map (fun s => (degree s, 2 * w s))) q =
          rankEulerCoefficient [source,dest] q + rankEulerCoefficient grades.table q := by
      have perm := (e.remaining_perm basis complete nodup).map (fun s => (degree s, 2 * w s))
      rw [rankEuler_perm perm q]
      simp only [List.map_cons, List.map_map]
      rw [destEq graded]
      change rankEulerCoefficient ([source,dest] ++
        (e.remaining basis).map (fun s => ((degree ∘ Subtype.val) s, 2 * (w ∘ Subtype.val) s))) q = _
      rw [rankEuler_append, (remainderGrading (e.reduced_gradedStep graded)).1]
    have freeParity : r % 2 = basis.length % 2 := by
      have length := e.remaining_length basis complete nodup
      omega
    let lifted := fun i => e.inclusion (cycles i)
    have liftedIndependent : IntegralRank.IndependentRationalCycles δ.map lifted :=
      e.includeIndependentCycles square independent
    have filtration (p : Int) :
        (RationalBarNatan.ofLinear δ square).HasNonzeroClassAbove w p ↔ ∃ q ∈ grades.free, 2 * p ≤ q.2 :=
      (e.underlyingAbove_iff square least p).trans (remainderFiltration p)
    by_cases unit : e.gap w = 0
    · refine ⟨r,m,powers,grades,?_,filtration,?_,positive,freeParity,⟨lifted,liftedIndependent⟩,
        ⟨e.discardUnitPair least ordered square filtered unit coords⟩⟩
      · intro graded
        have same : w e.source = w e.target := by
          change (w e.target - w e.source).toNat = 0 at unit
          omega
        obtain ⟨_,_,⟨restLead⟩,⟨restBasis⟩⟩ := remainderGrading (e.reduced_gradedStep graded)
        refine ⟨?_, ?_, ⟨e.restoreLeadingBasis least ordered filtered square same graded restLead⟩,
          ⟨e.restoreUnderlyingBasis square graded restBasis⟩⟩
        · intro q
          rw [eulerSplit graded, show dest = (source.1 + 1, source.2 + 0) by simp [dest, unit],
            degreeEulerTerm_pair]
          simp
        · intro strict
          exact (e.nonzero ((raisesBy_iff_columns basis complete nodup).mp strict e.source e.target (by omega))).elim
      · intro p
        rw [← remainderCut p]
        constructor
        · exact e.acyclicAbove_reduced square least
        · apply e.acyclicAbove_of_reduced square least
          intro below
          change (w e.target - w e.source).toNat = 0 at unit
          omega
    · refine ⟨r,m+1,PolynomialSummands.prependPowers (e.gap w) powers, grades.prepend source (e.gap w),
        ?_,filtration,?_,?_,freeParity,⟨lifted,liftedIndependent⟩,⟨e.adjoinPair least ordered square filtered coords⟩⟩
      · intro graded
        have gapPositive : 1 ≤ w e.target - w e.source := by
          change (w e.target - w e.source).toNat ≠ 0 at unit
          omega
        have strict := least.weaken gapPositive
        have restStrict := (e.reduced_raisesBy least).weaken gapPositive
        obtain ⟨_,tailPerm,_,⟨restBasis⟩⟩ := remainderGrading (e.reduced_gradedStep graded)
        have tailPerm := tailPerm restStrict
        have inputPerm : (basis.map (fun s => (degree s, 2 * w s))).Perm
            ([source,dest] ++ (e.remaining basis).map (fun s => (degree s.val, 2 * w s.val))) := by
          have perm := (e.remaining_perm basis complete nodup).map (fun s => (degree s, 2 * w s))
          simp only [List.map_cons, List.map_map] at perm
          rw [destEq graded] at perm
          exact perm
        have perm := inputPerm.trans ((tailPerm.append_left [source,dest]).trans (grades.prepend_table source (e.gap w)).symm)
        refine ⟨rankEuler_perm perm, fun _ => perm, ⟨?_⟩, ⟨e.restoreUnderlyingBasis square graded restBasis⟩⟩
        exact (HomogeneousHomologyBasis.ofZero _ _ (Linear.leading_eq_zero_of_raises strict) _
          basis complete nodup).permuteTable perm
      · intro p
        have targetWeight : 2 * w e.target = dest.2 := by
          change 2 * w e.target = 2 * w e.source + 2 * ((w e.target - w e.source).toNat : Int)
          omega
        constructor
        · intro acyclic
          obtain ⟨free,crossing⟩ := (remainderCut p).mp (e.acyclicAbove_reduced square least acyclic)
          refine ⟨free,?_⟩
          intro i
          cases i using Fin.cases with
          | zero =>
            change source.2 < 2 * p → dest.2 < 2 * p
            intro below
            have target := e.acyclicAbove_no_crossing square least acyclic
              (show w e.source < p from by dsimp [source] at below; omega)
            omega
          | succ i => exact crossing i
        · rintro ⟨free,crossing⟩
          refine e.acyclicAbove_of_reduced square least ?_ ((remainderCut p).mpr ⟨free,?_⟩)
          · intro below
            have target := crossing 0 (show source.2 < 2 * p from by dsimp [source]; omega)
            change dest.2 < 2 * p at target
            omega
          · intro i
            exact crossing i.succ
      · intro i
        cases i using Fin.cases with
        | zero => exact Nat.pos_of_ne_zero unit
        | succ i => exact positive i

/-- A pivot decomposition gives the polynomial summands, homogeneous
leading homology, and filtration support of the homology at H = 1.
Unit pivots contract in the leading differential. Once a positive-gap
pivot is reached, the leading differential is zero and all remaining
bidegrees survive. At H = 1 every pivot contracts. -/
theorem homologyCoordinates_with_filtration [DecidableEq α] (decomposition : FilteredDecomposition weight d)
    (basis : List α) (complete : ∀ t, t ∈ basis) (nodup : basis.Nodup)
    (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = RationalFiltration.zero) :
    ∀ (degree : α → Int),
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : PolynomialPivotDegrees r powers),
      (GradedStep degree degree 1 d →
        (∀ q, rankEulerCoefficient (basis.map (fun s => (degree s, 2 * weight s))) q =
          rankEulerCoefficient grades.table q) ∧
        (RaisesBy weight weight 1 d → (basis.map (fun s => (degree s, 2 * weight s))).Perm grades.table) ∧
        Nonempty (HomogeneousHomologyBasis (leadingComplex weight d filtered square)
          (fun s => (degree s, 2 * weight s)) grades.table) ∧
        Nonempty (HomogeneousHomologyBasis (RationalBarNatan.ofLinear d square)
          (fun s => (degree s, 0)) (grades.free.map (fun q => (q.1, 0))))) ∧
      (∀ p, (RationalBarNatan.ofLinear d square).HasNonzeroClassAbove weight p ↔
        ∃ q ∈ grades.free, 2 * p ≤ q.2) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = basis.length % 2 ∧
      (∃ cycles : Fin r → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles) ∧
      Nonempty (HModuleCoordinates (FilteredSlices.complex weight d filtered square)
        (FilteredSlices.multiplicationH d filtered square) (PolynomialSummands r powers)
        PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  intro degree
  obtain ⟨r,m,powers,grades,grading,filtration,_,positive,parity,independent,coords⟩ :=
    decomposition.homologyCoordinates_with_upper_cut basis complete nodup filtered square degree
  exact ⟨r,m,powers,grades,grading,filtration,positive,parity,independent,coords⟩

theorem homologyCoordinates_with_basis [DecidableEq α] (decomposition : FilteredDecomposition weight d)
    (basis : List α) (complete : ∀ t, t ∈ basis) (nodup : basis.Nodup)
    (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = RationalFiltration.zero) :
    ∀ (degree : α → Int),
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : PolynomialPivotDegrees r powers),
      (GradedStep degree degree 1 d →
        (∀ q, rankEulerCoefficient (basis.map (fun s => (degree s, 2 * weight s))) q =
          rankEulerCoefficient grades.table q) ∧
        (RaisesBy weight weight 1 d → (basis.map (fun s => (degree s, 2 * weight s))).Perm grades.table) ∧
        Nonempty (HomogeneousHomologyBasis (leadingComplex weight d filtered square)
          (fun s => (degree s, 2 * weight s)) grades.table) ∧
        Nonempty (HomogeneousHomologyBasis (RationalBarNatan.ofLinear d square)
          (fun s => (degree s, 0)) (grades.free.map (fun q => (q.1, 0))))) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = basis.length % 2 ∧
      (∃ cycles : Fin r → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles) ∧
      Nonempty (HModuleCoordinates (FilteredSlices.complex weight d filtered square)
        (FilteredSlices.multiplicationH d filtered square) (PolynomialSummands r powers)
        PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  intro degree
  obtain ⟨r,m,powers,grades,basisData,_,positive,parity,independent,coords⟩ :=
    decomposition.homologyCoordinates_with_filtration basis complete nodup filtered square degree
  exact ⟨r,m,powers,grades,basisData,positive,parity,independent,coords⟩

/-- The homology splitting records the degrees of the survivors and
positive pivot pairs. Their Euler coefficients agree with those of the
starting basis, since the discarded unit pairs cancel in each degree. -/
theorem homologyCoordinates_with_grading [DecidableEq α] (decomposition : FilteredDecomposition weight d)
    (basis : List α) (complete : ∀ t, t ∈ basis) (nodup : basis.Nodup)
    (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = RationalFiltration.zero) :
    ∀ (degree : α → Int),
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : PolynomialPivotDegrees r powers),
      (GradedStep degree degree 1 d → ∀ q, rankEulerCoefficient (basis.map (fun s => (degree s, 2 * weight s))) q =
        rankEulerCoefficient grades.table q) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = basis.length % 2 ∧
      (∃ cycles : Fin r → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles) ∧
      Nonempty (HModuleCoordinates (FilteredSlices.complex weight d filtered square)
        (FilteredSlices.multiplicationH d filtered square) (PolynomialSummands r powers)
        PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  intro degree
  obtain ⟨r,m,powers,grades,basisData,positive,parity,independent,coords⟩ :=
    decomposition.homologyCoordinates_with_basis basis complete nodup filtered square degree
  exact ⟨r,m,powers,grades,fun graded => (basisData graded).1,positive,parity,independent,coords⟩

/-- The homology of a finite filtered complex splits over H into the
surviving free coordinates and the cyclic summands of positive gap. -/
theorem homologyCoordinates [DecidableEq α] (decomposition : FilteredDecomposition weight d)
    (basis : List α) (complete : ∀ t, t ∈ basis) (nodup : basis.Nodup)
    (filtered : RaisesBy weight weight 0 d) (square : ∀ v, d (d v) = RationalFiltration.zero) :
    ∃ (r m : Nat) (powers : Fin m → Nat), (∀ i, 0 < powers i) ∧
      r % 2 = basis.length % 2 ∧
      (∃ cycles : Fin r → Cochain α, IntegralRank.IndependentRationalCycles d.map cycles) ∧
      Nonempty (HModuleCoordinates (FilteredSlices.complex weight d filtered square)
        (FilteredSlices.multiplicationH d filtered square) (PolynomialSummands r powers)
        PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  obtain ⟨r,m,powers,_,_,positive,parity,independent,coords⟩ :=
    decomposition.homologyCoordinates_with_grading basis complete nodup filtered square (fun _ => 0)
  exact ⟨r,m,powers,positive,parity,independent,coords⟩

end FilteredDecomposition

end Jones.Khovanov.RationalFiltration

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (HModuleCoordinates)
open RationalFiltration (PolynomialSummands)

variable {n : Nat}

/-- The concrete polynomial braid homology, ordinary homogeneous
reduced basis, and filtration support from the same pivot decomposition. -/
theorem exists_polynomialHomologyCoordinates_with_filtration (word : BraidWord n) :
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees r powers),
      (∀ q, rankEulerCoefficient ((ConcreteCube.states word).map (fun s => (s.bidegree.1, 2 * sliceWeight s))) q =
        rankEulerCoefficient grades.table q) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex word)
        (fun s => (s.bidegree.1, 2 * sliceWeight s)) grades.table) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis
        (ofLinear (specializedDifferential word) specializedDifferential_square)
        (fun s => (s.bidegree.1, 0)) (grades.free.map (fun q => (q.1, 0)))) ∧
      (∀ p, (ofLinear (specializedDifferential word) specializedDifferential_square).HasNonzeroClassAbove
        sliceWeight p ↔ ∃ q ∈ grades.free, 2 * p ≤ q.2) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = (ConcreteCube.states word).length % 2 ∧
      (∃ cycles : Fin r → RationalFiltration.Cochain (ConcreteCube.State word),
        IntegralRank.IndependentRationalCycles (specializedDifferential word).map cycles) ∧
      Nonempty (HModuleCoordinates (polynomialComplex word) (multiplicationH word)
        (PolynomialSummands r powers) PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  obtain ⟨decomposition⟩ := exists_concreteFilteredDecomposition word
  obtain ⟨r, m, powers, grades, gradedBasis, filtration, positive, parity, independent, ⟨coords⟩⟩ :=
    decomposition.homologyCoordinates_with_filtration
    (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)
    specializedDifferential_preserves specializedDifferential_square (fun s => s.bidegree.1)
  obtain ⟨euler,_,⟨leadingBasis⟩,underlyingBasis⟩ := gradedBasis specializedDifferential_graded
  refine ⟨r,m,powers,grades,euler,⟨leadingBasis_toReduced leadingBasis⟩,underlyingBasis,filtration,positive,parity,independent,⟨coords.precompose (toSliceChainMap word) ?_ ?_
    toSliceChainMap_multiplicationH⟩⟩
  · intro u v h
    simpa only [fromSliceChainMap_homology_toSliceChainMap] using congrArg (fromSliceChainMap word).homology h
  · exact fun u => ⟨(fromSliceChainMap word).homology u, toSliceChainMap_homology_fromSliceChainMap u⟩
theorem exists_polynomialHomologyCoordinates_with_basis (word : BraidWord n) :
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees r powers),
      (∀ q, rankEulerCoefficient ((ConcreteCube.states word).map (fun s => (s.bidegree.1, 2 * sliceWeight s))) q =
        rankEulerCoefficient grades.table q) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex word)
        (fun s => (s.bidegree.1, 2 * sliceWeight s)) grades.table) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis
        (ofLinear (specializedDifferential word) specializedDifferential_square)
        (fun s => (s.bidegree.1, 0)) (grades.free.map (fun q => (q.1, 0)))) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = (ConcreteCube.states word).length % 2 ∧
      (∃ cycles : Fin r → RationalFiltration.Cochain (ConcreteCube.State word),
        IntegralRank.IndependentRationalCycles (specializedDifferential word).map cycles) ∧
      Nonempty (HModuleCoordinates (polynomialComplex word) (multiplicationH word)
        (PolynomialSummands r powers) PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  obtain ⟨r,m,powers,grades,euler,leading,underlying,_,positive,parity,independent,coords⟩ :=
    exists_polynomialHomologyCoordinates_with_filtration word
  exact ⟨r,m,powers,grades,euler,leading,underlying,positive,parity,independent,coords⟩

/-- The positive-gap decomposition retains the signed Euler coefficients
with quantum weight measured in twice the half-degree. -/
theorem exists_polynomialHomologyCoordinates_with_grading (word : BraidWord n) :
    ∃ (r m : Nat) (powers : Fin m → Nat) (grades : RationalFiltration.PolynomialPivotDegrees r powers),
      (∀ q, rankEulerCoefficient ((ConcreteCube.states word).map (fun s => (s.bidegree.1, 2 * sliceWeight s))) q =
        rankEulerCoefficient grades.table q) ∧
      (∀ i, 0 < powers i) ∧
      r % 2 = (ConcreteCube.states word).length % 2 ∧
      (∃ cycles : Fin r → RationalFiltration.Cochain (ConcreteCube.State word),
        IntegralRank.IndependentRationalCycles (specializedDifferential word).map cycles) ∧
      Nonempty (HModuleCoordinates (polynomialComplex word) (multiplicationH word)
        (PolynomialSummands r powers) PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  obtain ⟨r,m,powers,grades,euler,_,_,positive,parity,independent,coords⟩ := exists_polynomialHomologyCoordinates_with_basis word
  exact ⟨r,m,powers,grades,euler,positive,parity,independent,coords⟩

/-- A concrete polynomial braid complex has finitely many free summands
and cyclic summands of positive H-exponent. -/
theorem exists_polynomialHomologyCoordinates (word : BraidWord n) :
    ∃ (r m : Nat) (powers : Fin m → Nat), (∀ i, 0 < powers i) ∧
      r % 2 = (ConcreteCube.states word).length % 2 ∧
      (∃ cycles : Fin r → RationalFiltration.Cochain (ConcreteCube.State word),
        IntegralRank.IndependentRationalCycles (specializedDifferential word).map cycles) ∧
      Nonempty (HModuleCoordinates (polynomialComplex word) (multiplicationH word)
        (PolynomialSummands r powers) PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  obtain ⟨r,m,powers,_,_,positive,parity,independent,coords⟩ :=
    exists_polynomialHomologyCoordinates_with_grading word
  exact ⟨r,m,powers,positive,parity,independent,coords⟩

/-- A decomposition with one free generator supplies the hypothesis
for the concrete reduced and unreduced rank formulas. -/
def cyclicHomologyComparison_of_one_free {word : BraidWord n} {m : Nat} {powers : Fin m → Nat}
    (coords : HModuleCoordinates (polynomialComplex word) (multiplicationH word)
      (PolynomialSummands 1 powers) PolynomialSummands.subScaled PolynomialSummands.mulH) :
    CyclicHomologyComparison word powers := by
  let tangle := coords.postcompose PolynomialSummands.toTangle PolynomialSummands.toTangle_injective
    PolynomialSummands.toTangle_surjective (fun u a v => PolynomialSummands.toTangle_subScaled u v a)
    PolynomialSummands.toTangle_mulH
  exact ⟨tangle.read, tangle.injective, tangle.surjective, tangle.read_combine, tangle.read_shift⟩

end Jones.Khovanov.RationalBarNatan
