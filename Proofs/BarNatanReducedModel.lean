import Proofs.KhovanovReduction
import Proofs.KhovanovFilteredPairing
import Proofs.KhovanovFilteredPage
import Proofs.KhovanovFilteredAcyclicity
import Proofs.KhovanovColumnCache
import Proofs.BarNatanFilteredComplex

/-! Lift the ordinary pivot sequence to the filtered Bar–Natan complex. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

private abbrev quantum (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).2
private abbrev homological (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).1

private theorem filtered_retract_agree (c : FiniteComplex) (e : Entry c.differential)
    {d : Complex c.Index} (same : quantum c e.source = quantum c e.target)
    (agree : Agree (quantum c) c.differential d) {q : Int} {v : Vector c.Index}
    (above : Above (quantum c) q v) (t : e.Surviving) (low : quantum c t.val < q+2) :
    (e.onFiltered same agree).retract v t = e.retract v t := by
  let lifted := e.onFiltered same agree
  have hAbove : Above (quantum c) q (e.h v) := by
    intro s below
    by_cases atSource : s = e.source
    · subst s
      have atTarget : quantum c e.target < q := same ▸ below
      simp [Entry.h, scale, above e.target atTarget]
    · simp [Entry.h, scale, basis, Ne.symm atSource]
  have noH (u : Vector c.Index) : e.h u t.val = false := by
    simp [Entry.h, scale, basis, Ne.symm t.property.1]
  have sameH : lifted.h = e.h := rfl
  change lifted.retract v t = e.retract v t
  simp only [Entry.retract, Entry.restrict, Entry.project, add, sameH, noH, Bool.xor_false]
  rw [← agree hAbove t.val low]

/-- The surviving ordinary homology basis with its transferred filtered
map and inverse maps on deformed homology. -/
structure FilteredModel {c : FiniteComplex} (ordinary : NormalForm c) (d : Complex c.Index) where
  transferred : Complex ordinary.terminal.Index
  raises : ∀ {q v}, Above (quantum ordinary.terminal) q v →
    Above (quantum ordinary.terminal) (q + 2) (transferred.d v)
  homologicalShift : RaisesDegree (homological ordinary.terminal) transferred
  toOriginal : transferred.Homology → d.Homology
  fromOriginal : d.Homology → transferred.Homology
  to_from : ∀ x, toOriginal (fromOriginal x) = x
  from_to : ∀ x, fromOriginal (toOriginal x) = x
  from_zero : fromOriginal d.zeroClass = transferred.zeroClass
  from_degree : ∀ {p x}, d.classInDegree (homological c) p x →
    transferred.classInDegree (homological ordinary.terminal) p (fromOriginal x)
  classAbove_iff : ∀ {q x}, d.classAbove (quantum c) q x ↔
    transferred.classAbove (quantum ordinary.terminal) q (fromOriginal x)
  lowerVector : Vector c.Index → Vector ordinary.terminal.Index
  lower_add : ∀ u v, lowerVector (add u v) = add (lowerVector u) (lowerVector v)
  lower_zero : lowerVector zero = zero
  lower_chain : ∀ v, lowerVector (d.d v) = transferred.d (lowerVector v)
  lower_above : ∀ {q v}, Above (quantum c) q v → Above (quantum ordinary.terminal) q (lowerVector v)
  lower_degree : ∀ {p v}, supportedIn (homological c) p v →
    supportedIn (homological ordinary.terminal) p (lowerVector v)
  bounds_above_of_lower : ∀ {q v}, Above (quantum c) q v → d.d v = zero →
    BoundsAbove transferred (quantum ordinary.terminal) q (lowerVector v) →
      BoundsAbove d (quantum c) q v
  lift_upper_cycle : ∀ {q p v}, Above (quantum ordinary.terminal) q v →
    supportedIn (homological ordinary.terminal) p v → transferred.d v = zero →
      ∃ w, Above (quantum c) q w ∧ supportedIn (homological c) p w ∧ d.d w = zero ∧ lowerVector w = v
  lower_representative : ∀ v : d.Cycle,
    Quotient.mk _ ⟨lowerVector v.val, by rw [← lower_chain, v.property, lower_zero]⟩ =
      fromOriginal (Quotient.mk _ v)
  pageRank_iff : ∀ {r q : Int} {n : Nat}, 0 < r →
    (HasPageRank d (quantum c) r q n ↔ HasPageRank transferred (quantum ordinary.terminal) r q n)
  cachedColumns : Unit → ColumnCache ordinary.terminal.nodes transferred

private def LeadingAgrees {c : FiniteComplex} {ordinary : NormalForm c} {d : Complex c.Index}
    (model : FilteredModel ordinary d) : Prop :=
  ∀ {q} (v : c.differential.Cycle), Above (quantum c) q v.val →
    ∀ t, quantum ordinary.terminal t = q →
      model.lowerVector v.val t = ordinary.homologyCoordinates (Quotient.mk _ v) t

private abbrev LeadingModel {c : FiniteComplex} (ordinary : NormalForm c) (d : Complex c.Index) :=
  {model : FilteredModel ordinary d // LeadingAgrees model ∧
    (∀ q, AcyclicAbove model.transferred (quantum ordinary.terminal) q → AcyclicAbove d (quantum c) q) ∧
    (∀ q, AcyclicBelow model.transferred (quantum ordinary.terminal) q → AcyclicBelow d (quantum c) q)}

private def modelWithin (fuel : Nat) (c : FiniteComplex) (bound : c.nodes.length ≤ fuel)
    (d : Complex c.Index) (keepOrdinary : Preserves (quantum c) c.differential)
    (keepDeformed : Preserves (quantum c) d) (agree : Agree (quantum c) c.differential d)
    (shift : RaisesDegree (homological c) d) (columns : Unit → ColumnCache c.nodes d) :
    LeadingModel (reduceWithin fuel c bound) d := by
  match hf : c.findPivot with
  | none =>
    unfold reduceWithin
    split
    · refine ⟨{
              transferred := d
              raises := fun h a ha => (agree h a ha).symm.trans
                (congrFun (c.differential_eq_zero_of_no_pivot hf _) a)
              homologicalShift := shift
              toOriginal := id
              fromOriginal := id
              to_from := fun _ => rfl
              from_to := fun _ => rfl
              from_zero := rfl
              from_degree := fun h => h
              classAbove_iff := Iff.rfl
              lowerVector := id
              lower_add := fun _ _ => rfl
              lower_zero := rfl
              lower_chain := fun _ => rfl
              lower_above := fun h => h
              lower_degree := fun h => h
              bounds_above_of_lower := fun _ _ h => h
              lift_upper_cycle := fun {q p v} high degree closed => ⟨v,high,degree,closed,rfl⟩
              lower_representative := fun _ => rfl
              pageRank_iff := fun _ => Iff.rfl
              cachedColumns := columns }, ?_⟩
      exact ⟨fun _ _ _ _ => rfl, fun _ h => h, fun _ h => h⟩
    · rename_i other found
      have contra := hf.symm.trans found
      simp at contra
  | some e =>
    have size := c.remove_length e
    have pivotDegree := c.degree_of_nonzero ((c.coefficient_eq e.source e.target).trans e.nonzero)
    have same : quantum c e.source = quantum c e.target := (congrArg Prod.snd pivotDegree).symm
    have adjacent : homological c e.target = homological c e.source + 1 := congrArg Prod.fst pivotDegree
    let lifted := e.onFiltered same agree
    match fuel with
    | 0 => omega
    | k + 1 =>
      have fewer : (c.remove e).nodes.length ≤ k := by omega
      let tailWithLeading := modelWithin k (c.remove e) fewer lifted.reduced
        (e.reduced_preserves same keepOrdinary) (lifted.reduced_preserves same keepDeformed)
        (e.reduced_agree same keepOrdinary keepDeformed agree)
        (lifted.reduced_raises_degree adjacent shift)
        (fun _ => (columns ()).cancel c.complete lifted)
      let tail := tailWithLeading.val
      have gap : quantum c lifted.target - quantum c lifted.source ≤ 0 := by
        change quantum c e.target - quantum c e.source ≤ 0
        omega
      have keep : RaisesFiltration (quantum c) 0 d := fun hv => by
        simpa only [Int.add_zero] using keepDeformed hv
      have sameSide (q : Int) : quantum c lifted.source < q → quantum c lifted.target < q := by
        change quantum c e.source < q → quantum c e.target < q
        rw [same]
        exact id
      have back : homological c lifted.source = homological c lifted.target - 1 := by
        change homological c e.source = homological c e.target - 1
        omega
      have undo (j : Int) : (j - 1) + 1 = j := by omega
      have undo' (j : Int) : (j + 1) - 1 = j := by omega
      unfold reduceWithin
      split
      · rename_i absent
        have contra := hf.symm.trans absent
        simp at contra
      · rename_i other found
        have eq := Option.some.inj (found.symm.trans hf)
        subst other
        refine ⟨{
                transferred := tail.transferred
                raises := tail.raises
                homologicalShift := tail.homologicalShift
                toOriginal := fun h => lifted.onHomology (tail.toOriginal h)
                fromOriginal := fun h => tail.fromOriginal (lifted.fromHomology h)
                to_from := fun h => (congrArg lifted.onHomology (tail.to_from (lifted.fromHomology h))).trans
                  (lifted.onHomology_fromHomology h)
                from_to := fun h => (congrArg tail.fromOriginal (lifted.fromHomology_onHomology (tail.toOriginal h))).trans
                  (tail.from_to h)
                from_zero := (congrArg tail.fromOriginal lifted.fromHomology_zeroClass).trans tail.from_zero
                from_degree := fun h => tail.from_degree (lifted.fromHomology_degree adjacent shift h)
                classAbove_iff := fun {q x} => (lifted.classAbove_cancel_iff (q := q) gap keep x).trans tail.classAbove_iff
                lowerVector := fun v => tail.lowerVector (lifted.retract v)
                lower_add := fun u v => (congrArg tail.lowerVector (lifted.retract_add u v)).trans (tail.lower_add _ _)
                lower_zero := (congrArg tail.lowerVector lifted.retract_zero).trans tail.lower_zero
                lower_chain := fun v => (congrArg tail.lowerVector (lifted.retract_chain v)).trans (tail.lower_chain _)
                lower_above := fun h => tail.lower_above (lifted.retract_above gap keep h)
                lower_degree := fun h => tail.lower_degree
                  (lifted.retract_supported (homological c) (· + 1) (· - 1) undo undo' back shift h)
                bounds_above_of_lower := fun {q v} high closed h => by
                  have retractCycle : lifted.reduced.d (lifted.retract v) = zero := by
                    rw [← lifted.retract_chain, closed, lifted.retract_zero]
                  exact lifted.boundsAbove_of_retract gap keep (sameSide q) high closed
                    (tail.bounds_above_of_lower (lifted.retract_above gap keep high) retractCycle h)
                lift_upper_cycle := fun high graded closed => by
                  obtain ⟨w,wHigh,wDegree,wClosed,read⟩ := tail.lift_upper_cycle high graded closed
                  refine ⟨lifted.inclusion w, lifted.inclusion_above gap keep wHigh,
                    lifted.inclusion_supported (homological c) (· + 1) (· - 1) undo undo' back shift wDegree, ?_, ?_⟩
                  · exact (lifted.include_chain w).symm.trans
                      ((congrArg lifted.inclusion wClosed).trans lifted.inclusion_zero)
                  · exact (congrArg tail.lowerVector (lifted.retract_include w)).trans read
                lower_representative := fun v => tail.lower_representative
                  ⟨lifted.retract v.val, (lifted.retract_chain v.val).symm.trans
                    ((congrArg lifted.retract v.property).trans lifted.retract_zero)⟩
                pageRank_iff := fun {r q n} positive =>
                  (lifted.pageRank_cancel_iff (r := r) (q := q) gap keep positive n).trans
                    (tail.pageRank_iff positive)
                cachedColumns := tail.cachedColumns }, ?_⟩
        refine ⟨?_, fun q h => lifted.acyclicAbove_of_reduced gap keep (sameSide q)
          (tailWithLeading.property.2.1 q h),
          fun q h => lifted.acyclicBelow_of_reduced gap keep (sameSide q)
            (tailWithLeading.property.2.2 q h)⟩
        intro q v above t grade
        have ordinaryKeep : RaisesFiltration (quantum c) 0 c.differential := fun hv => by
          simpa only [Int.add_zero] using keepOrdinary hv
        have ordinaryGap : quantum c e.target - quantum c e.source ≤ 0 := by omega
        let lowered : (c.remove e).differential.Cycle :=
          ⟨e.retract v.val, (e.retract_chain v.val).symm.trans
            ((congrArg e.retract v.property).trans e.retract_zero)⟩
        have loweredAbove : Above (quantum (c.remove e)) q lowered.val :=
          e.retract_above ordinaryGap ordinaryKeep above
        have higher : Above (quantum (c.remove e)) (q+1) (add (lifted.retract v.val) lowered.val) := by
          intro s low
          change quantum c s.val < q+1 at low
          have equality := filtered_retract_agree c e same agree above s (by omega)
          change (lifted.retract v.val s ^^ e.retract v.val s) = false
          rw [equality, Bool.xor_self]
        change quantum (reduceWithin k (c.remove e) fewer).terminal t = q at grade
        have low : quantum (reduceWithin k (c.remove e) fewer).terminal t < q+1 := by omega
        have leading := (congrFun (tail.lower_add (lifted.retract v.val) lowered.val) t).symm.trans
          (tail.lower_above higher t low)
        have equal : tail.lowerVector (lifted.retract v.val) t = tail.lowerVector lowered.val t := by
          change (tail.lowerVector (lifted.retract v.val) t ^^ tail.lowerVector lowered.val t) = false at leading
          cases a : tail.lowerVector (lifted.retract v.val) t <;>
            cases b : tail.lowerVector lowered.val t <;> simp_all
        exact equal.trans (tailWithLeading.property.1 lowered loweredAbove t grade)
termination_by structural fuel

/-- Replay the ordinary certified cancellation steps on the filtered complex. -/
def filteredModel (c : FiniteComplex) (d : Complex c.Index)
    (keepOrdinary : Preserves (quantum c) c.differential) (keepDeformed : Preserves (quantum c) d)
    (agree : Agree (quantum c) c.differential d) (shift : RaisesDegree (homological c) d) :
    FilteredModel (reduce c) d :=
  (modelWithin _ c (Nat.le_refl _) d keepOrdinary keepDeformed agree shift
    (fun _ => ColumnCache.ofCoefficients c.complete (fun s t => d.d (basis s) t) (fun _ _ => rfl))).val

theorem monomial_raises_homological (b : Braid) :
    RaisesDegree (fun s : ConcreteCube.State b.word => s.bidegree.1) (monomialComplex b.word) := by
  intro p v support
  change supportedIn _ (p + 1) (BarNatanConcreteSaddles.extendWith _ v)
  rw [BarNatanConcreteSaddles.extendWith_deformed]
  exact (LinearizedCube.complex_raises_homological_degree support).add (by
    intro t outside
    unfold BarNatanConcreteSaddles.extendWith
    rw [← Linearization.sum_false (ConcreteCube.states b.word)]
    apply Linearization.sum_congr
    intro s _
    rw [← Linearization.sum_false (List.finRange b.word.length)]
    apply Linearization.sum_congr
    intro i _
    by_cases nonzero : BarNatanConcreteSaddles.edgeCoefficient
        BarNatanConcreteSaddles.correctionRule i s t = true
    · obtain ⟨enabled, raised, localTerm⟩ :=
        (BarNatanConcreteSaddles.edgeCoefficient_iff _ _ _ _).mp nonzero
      have degree := congrArg Prod.fst
        (BarNatanConcreteSaddles.correction_bidegree i s t enabled raised localTerm)
      have no : s.bidegree.1 ≠ p := fun eq => outside (degree.trans (congrArg (· + 1) eq))
      rw [support s no, Bool.false_and]
    · rw [Bool.eq_false_iff.mpr nonzero, Bool.and_false])

open BarNatanConcreteSaddles Linearization in
private def braidCorrectionEntry {n : Nat} {word : BraidWord n} (s t : ConcreteCube.State word) : Bool :=
  if t.bidegree = (s.bidegree.1+1, s.bidegree.2+2) then
    sum (List.finRange word.length) (fun i => edgeCoefficient correctionRule i s t)
  else false

open BarNatanConcreteSaddles in
private theorem braidCorrectionEntry_correct {n : Nat} {word : BraidWord n} (s t : ConcreteCube.State word) :
    braidCorrectionEntry s t = extendWith correctionRule (basis s) t := by
  unfold braidCorrectionEntry
  split
  · have delta : basis s = (fun a => s == a) := by
      funext a
      by_cases same : s = a <;> simp [basis, same]
    exact (extendWith_basis_coefficient correctionRule s t).symm.trans
      (congrArg (fun v => extendWith correctionRule v t) delta.symm)
  · rename_i wrong
    have support : supportedIn ConcreteCube.State.bidegree s.bidegree (basis s) :=
      fun a different => decide_eq_false (fun eq : s = a => different (eq ▸ rfl))
    exact (correction_supported support t wrong).symm

open BarNatanConcreteSaddles in
private def braidMonomialColumns (b : Braid) : ColumnCache (ofBraid b).nodes
    (show Complex (ofBraid b).Index from monomialComplex b.word) := by
  let c := ofBraid b
  refine ColumnCache.ofCoefficients c.complete (fun s t => c.coefficient s t ^^ braidCorrectionEntry s t) ?_
  intro s t
  have ordinary := c.coefficient_eq s t
  have correction := braidCorrectionEntry_correct s t
  have entry := congrFun (extendWith_deformed (basis s)) t
  calc
    _ = (c.differential.d (basis s) t ^^ braidCorrectionEntry s t) :=
      congrArg (fun x => x ^^ braidCorrectionEntry s t) ordinary
    _ = (c.differential.d (basis s) t ^^ extendWith correctionRule (basis s) t) :=
      congrArg (fun x => c.differential.d (basis s) t ^^ x) correction
    _ = _ := entry.symm

/-- The transferred Bar–Natan differential on the certified ordinary
homology basis. It increases quantum filtration by at least two. -/
def braidFilteredModel (b : Braid) : FilteredModel (braidNormalForm b)
    (show Complex (ofBraid b).Index from monomialComplex b.word) :=
  (modelWithin _ (ofBraid b) (Nat.le_refl _) (monomialComplex b.word) (fun h => ordinary_filtered h)
    (fun h => monomial_filtered h) (by
      intro q v h t near
      change (LinearizedCube.complex b.word).d v t = (monomialComplex b.word).d v t
      change t.bidegree.2 < q + 2 at near
      have correction := correction_raises_filtration h t near
      have sum := BarNatanConcreteSaddles.extendWith_deformed (word := b.word) v
      have atTerm := congrFun sum t
      change (monomialComplex b.word).d v t = (((LinearizedCube.complex b.word).d v t) ^^
        BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.correctionRule v t) at atTerm
      rw [atTerm, correction, Bool.xor_false]) (monomial_raises_homological b) (fun _ => braidMonomialColumns b)).val

/-- At the lowest quantum degree of an ordinary cycle, filtered reduction
gives its ordinary homology coordinates. -/
theorem braidFilteredModel_lower_leading (b : Braid) {q : Int}
    (v : (ofBraid b).differential.Cycle) (above : Above (quantum (ofBraid b)) q v.val)
    (t : (braidNormalForm b).terminal.Index) (grade : quantum (braidNormalForm b).terminal t = q) :
    (braidFilteredModel b).lowerVector v.val t =
      (braidNormalForm b).homologyCoordinates (Quotient.mk _ v) t := by
  unfold braidFilteredModel
  exact (modelWithin _ _ _ _ _ _ _ _ _).property.1 v above t grade

theorem braidFilteredModel_acyclicAbove (b : Braid) (q : Int) :
    AcyclicAbove (braidFilteredModel b).transferred (quantum (braidNormalForm b).terminal) q →
      AcyclicAbove (monomialComplex b.word) (fun s => s.bidegree.2) q := by
  unfold braidFilteredModel
  exact (modelWithin _ _ _ _ _ _ _ _ _).property.2.1 q

theorem braidFilteredModel_acyclicBelow (b : Braid) (q : Int) :
    AcyclicBelow (braidFilteredModel b).transferred (quantum (braidNormalForm b).terminal) q →
      AcyclicBelow (monomialComplex b.word) (fun s => s.bidegree.2) q := by
  unfold braidFilteredModel
  exact (modelWithin _ _ _ _ _ _ _ _ _).property.2.2 q

/-- The transferred knot complex has one canonical homology coefficient. -/
def transferredCoefficient (b : Braid) : (braidFilteredModel b).transferred.Homology → Bool :=
  fun h => monomialCoefficient b ((braidFilteredModel b).toOriginal h)

def transferredClass (b : Braid) (c : Bool) : (braidFilteredModel b).transferred.Homology :=
  (braidFilteredModel b).fromOriginal (monomialClass b c)

theorem transferredCoefficient_class (b : Braid) (c : Bool) :
    transferredCoefficient b (transferredClass b c) = c := by
  unfold transferredCoefficient transferredClass
  exact (congrArg (monomialCoefficient b) ((braidFilteredModel b).to_from (monomialClass b c))).trans
    (monomialCoefficient_class b c)

theorem transferredClass_coefficient (b : Braid) (knot : IsKnot b)
    (h : (braidFilteredModel b).transferred.Homology) :
    transferredClass b (transferredCoefficient b h) = h := by
  unfold transferredCoefficient transferredClass
  exact (congrArg (braidFilteredModel b).fromOriginal
    (monomialClass_coefficient b knot ((braidFilteredModel b).toOriginal h))).trans
      ((braidFilteredModel b).from_to h)

private theorem coefficients_have_degrees (b : Braid)
    {s t : (braidNormalForm b).terminal.Index}
    (nonzero : (braidFilteredModel b).transferred.d (basis s) t = true) :
    homological (braidNormalForm b).terminal t = homological (braidNormalForm b).terminal s + 1 ∧
      quantum (braidNormalForm b).terminal s + 2 ≤ quantum (braidNormalForm b).terminal t := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  have input : supportedIn (homological c) (homological c s) (basis s) := by
    intro x h
    have ne : s ≠ x := fun eq => h (congrArg (homological c) eq.symm)
    simp [basis, ne]
  constructor
  · apply Classical.byContradiction
    intro h
    exact Bool.false_ne_true ((m.homologicalShift input t h).symm.trans nonzero)
  · apply Int.le_of_not_gt
    intro h
    exact Bool.false_ne_true ((m.raises (basis_above (quantum c) s) t h).symm.trans nonzero)

/-- The transferred complex of a knot has one surviving homology coordinate. -/
def transferredOneCoordinate (b : Braid) (knot : IsKnot b) :
    OneCoordinate (braidFilteredModel b).transferred where
  coordinate := transferredCoefficient b
  representative := transferredClass b
  coordinate_rep := transferredCoefficient_class b
  rep_coordinate := transferredClass_coefficient b knot

theorem transferredClass_in_degree_zero (b : Braid) (knot : IsKnot b) (value : Bool) :
    (braidFilteredModel b).transferred.classInDegree (homological (braidNormalForm b).terminal) 0
      (transferredClass b value) :=
  (braidFilteredModel b).from_degree (monomialClass_in_degree_zero b knot value)

theorem transferredClass_nonzero (b : Braid) :
    transferredClass b true ≠ (braidFilteredModel b).transferred.zeroClass := by
  intro zero
  let m := braidFilteredModel b
  have h : m.fromOriginal (monomialClass b true) = m.fromOriginal (monomialComplex b.word).zeroClass :=
    zero.trans m.from_zero.symm
  exact monomialClass_nonzero b ((m.to_from _).symm.trans ((congrArg m.toOriginal h).trans (m.to_from _)))

private theorem terminal_single_of_zero (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ v, (braidFilteredModel b).transferred.d v = zero) :
    (homologyDegrees b).length = 1 := by
  let c := (braidNormalForm b).terminal
  obtain ⟨a, ha⟩ := (transferredOneCoordinate b knot).singleton_basis c.nodes c.nodup c.complete vanishes
  change (c.nodes.map c.degree).length = 1
  rw [ha]
  rfl

/-- A knot whose ordinary reduced homology has no possible pair for a
quantum-raising differential has exactly one ordinary homology generator. -/
theorem rank_one_of_no_quantum_raising_pair (b : Braid) (knot : IsKnot b)
    (noPair : ∀ p ∈ homologyDegrees b, ∀ q ∈ homologyDegrees b,
      q.1 = p.1 + 1 → q.2 < p.2 + 2) :
    (homologyDegrees b).length = 1 := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  apply terminal_single_of_zero b knot
  apply c.differential_eq_zero_of_zero_columns m.transferred
  intro s t
  apply Bool.eq_false_iff.mpr
  intro nonzero
  have ⟨gap,raise⟩ := coefficients_have_degrees b nonzero
  have hs : c.degree s ∈ homologyDegrees b := List.mem_map_of_mem (c.complete s)
  have ht : c.degree t ∈ homologyDegrees b := List.mem_map_of_mem (c.complete t)
  exact (Int.not_lt_of_ge raise) (noPair _ hs _ ht gap)

/-- Extra ordinary generators force an adjacent homological pair with
quantum separation at least two. -/
theorem exists_quantum_raising_pair_of_rank_ne_one (b : Braid) (knot : IsKnot b)
    (rank : (homologyDegrees b).length ≠ 1) :
    ∃ p ∈ homologyDegrees b, ∃ q ∈ homologyDegrees b, q.1 = p.1 + 1 ∧ p.2 + 2 ≤ q.2 := by
  apply Classical.byContradiction
  intro absent
  apply rank (rank_one_of_no_quantum_raising_pair b knot ?_)
  intro p hp q hq shift
  apply Int.lt_of_not_ge
  intro raise
  exact absent ⟨p,hp,q,hq,shift,raise⟩

end Jones.Khovanov.Reduction
