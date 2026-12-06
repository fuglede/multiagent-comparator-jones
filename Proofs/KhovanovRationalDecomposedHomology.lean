import Proofs.KhovanovRationalPivotSplitHomology
import Proofs.KhovanovRationalPolynomialSummands
import Proofs.KhovanovRationalBarNatanRank

/-! Assemble a finite filtered pivot decomposition into the free
and H-power cyclic summands of polynomial homology. -/

namespace Jones.Khovanov.RationalFiltration

open RationalHomology (HModuleCoordinates Complex)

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
  induction decomposition with
  | zero vanishes =>
    exact ⟨basis.length, 0, fun _ => 0, Fin.elim0, rfl, independentCycles_of_zero basis nodup vanishes,
      ⟨zeroHomologyCoordinates basis complete nodup filtered square vanishes⟩⟩
  | @pair β dec w δ e least ordered next ih =>
    obtain ⟨r,m,powers,positive,parity,⟨cycles,independent⟩,⟨coords⟩⟩ := ih (e.remaining basis) (e.mem_remaining basis complete)
      (e.remaining_nodup basis nodup) (e.reduced_preserves least ordered) (e.reduced_square square)
    have freeParity : r % 2 = basis.length % 2 := by
      have length := e.remaining_length basis complete nodup
      omega
    let lifted := fun i => e.inclusion (cycles i)
    have liftedIndependent : IntegralRank.IndependentRationalCycles δ.map lifted :=
      e.includeIndependentCycles square independent
    by_cases unit : e.gap w = 0
    · exact ⟨r,m,powers,positive,freeParity,⟨lifted,liftedIndependent⟩,
        ⟨e.discardUnitPair least ordered square filtered unit coords⟩⟩
    · refine ⟨r,m+1,PolynomialSummands.prependPowers (e.gap w) powers, ?_,freeParity,⟨lifted,liftedIndependent⟩,
        ⟨e.adjoinPair least ordered square filtered coords⟩⟩
      intro i
      cases i using Fin.cases with
      | zero => exact Nat.pos_of_ne_zero unit
      | succ i => exact positive i

end FilteredDecomposition

end Jones.Khovanov.RationalFiltration

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (HModuleCoordinates)
open RationalFiltration (PolynomialSummands)

variable {n : Nat}

/-- A concrete polynomial braid complex has finitely many free summands
and cyclic summands of positive H-exponent. -/
theorem exists_polynomialHomologyCoordinates (word : BraidWord n) :
    ∃ (r m : Nat) (powers : Fin m → Nat), (∀ i, 0 < powers i) ∧
      r % 2 = (ConcreteCube.states word).length % 2 ∧
      (∃ cycles : Fin r → RationalFiltration.Cochain (ConcreteCube.State word),
        IntegralRank.IndependentRationalCycles (specializedDifferential word).map cycles) ∧
      Nonempty (HModuleCoordinates (polynomialComplex word) (multiplicationH word)
        (PolynomialSummands r powers) PolynomialSummands.subScaled PolynomialSummands.mulH) := by
  obtain ⟨decomposition⟩ := exists_concreteFilteredDecomposition word
  obtain ⟨r, m, powers, positive, parity, independent, ⟨coords⟩⟩ := decomposition.homologyCoordinates
    (ConcreteCube.states word) ConcreteCube.mem_states (ConcreteCube.states_nodup word)
    specializedDifferential_preserves specializedDifferential_square
  refine ⟨r,m,powers,positive,parity,independent,⟨coords.precompose (toSliceChainMap word) ?_ ?_
    toSliceChainMap_multiplicationH⟩⟩
  · intro u v h
    simpa only [fromSliceChainMap_homology_toSliceChainMap] using congrArg (fromSliceChainMap word).homology h
  · exact fun u => ⟨(fromSliceChainMap word).homology u, toSliceChainMap_homology_fromSliceChainMap u⟩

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
