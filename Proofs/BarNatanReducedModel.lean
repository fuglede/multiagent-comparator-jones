import Proofs.KhovanovReduction
import Proofs.KhovanovFilteredPivot
import Proofs.BarNatanFilteredComplex

/-! Lift the ordinary pivot sequence to the filtered Bar–Natan complex. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

private abbrev quantum (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).2
private abbrev homological (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).1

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

private def modelWithin (fuel : Nat) (c : FiniteComplex) (bound : c.nodes.length ≤ fuel)
    (d : Complex c.Index) (keepOrdinary : Preserves (quantum c) c.differential)
    (keepDeformed : Preserves (quantum c) d) (agree : Agree (quantum c) c.differential d)
    (shift : RaisesDegree (homological c) d) :
    FilteredModel (reduceWithin fuel c bound) d := by
  match hf : c.findPivot with
  | none =>
    unfold reduceWithin
    split
    · exact { transferred := d
              raises := fun h a ha => (agree h a ha).symm.trans
                (congrFun (c.differential_eq_zero_of_no_pivot hf _) a)
              homologicalShift := shift
              toOriginal := id
              fromOriginal := id
              to_from := fun _ => rfl
              from_to := fun _ => rfl }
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
      have tail := modelWithin k (c.remove e) fewer lifted.reduced
        (e.reduced_preserves same keepOrdinary) (lifted.reduced_preserves same keepDeformed)
        (e.reduced_agree same keepOrdinary keepDeformed agree)
        (lifted.reduced_raises_degree adjacent shift)
      unfold reduceWithin
      split
      · rename_i absent
        have contra := hf.symm.trans absent
        simp at contra
      · rename_i other found
        have eq := Option.some.inj (found.symm.trans hf)
        subst other
        exact { transferred := tail.transferred
                raises := tail.raises
                homologicalShift := tail.homologicalShift
                toOriginal := fun h => lifted.onHomology (tail.toOriginal h)
                fromOriginal := fun h => tail.fromOriginal (lifted.fromHomology h)
                to_from := fun h => (congrArg lifted.onHomology (tail.to_from (lifted.fromHomology h))).trans
                  (lifted.onHomology_fromHomology h)
                from_to := fun h => (congrArg tail.fromOriginal (lifted.fromHomology_onHomology (tail.toOriginal h))).trans
                  (tail.from_to h) }
termination_by structural fuel

/-- Replay the ordinary certified cancellation steps on the filtered complex. -/
def filteredModel (c : FiniteComplex) (d : Complex c.Index)
    (keepOrdinary : Preserves (quantum c) c.differential) (keepDeformed : Preserves (quantum c) d)
    (agree : Agree (quantum c) c.differential d) (shift : RaisesDegree (homological c) d) :
    FilteredModel (reduce c) d :=
  modelWithin _ c (Nat.le_refl _) d keepOrdinary keepDeformed agree shift

private theorem monomial_raises_homological (b : Braid) :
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

/-- The transferred Bar–Natan differential on the certified ordinary
homology basis. It increases quantum filtration by at least two. -/
def braidFilteredModel (b : Braid) : FilteredModel (braidNormalForm b)
    (show Complex (ofBraid b).Index from monomialComplex b.word) :=
  filteredModel (ofBraid b) (monomialComplex b.word) (fun h => ordinary_filtered h)
    (fun h => monomial_filtered h) (by
      intro q v h t near
      change (LinearizedCube.complex b.word).d v t = (monomialComplex b.word).d v t
      change t.bidegree.2 < q + 2 at near
      have correction := correction_raises_filtration h t near
      have sum := BarNatanConcreteSaddles.extendWith_deformed (word := b.word) v
      have atTerm := congrFun sum t
      change (monomialComplex b.word).d v t = (((LinearizedCube.complex b.word).d v t) ^^
        BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.correctionRule v t) at atTerm
      rw [atTerm, correction, Bool.xor_false]) (monomial_raises_homological b)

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

private theorem terminal_single_of_zero (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ v, (braidFilteredModel b).transferred.d v = zero) :
    (homologyDegrees b).length = 1 := by
  let c := (braidNormalForm b).terminal
  let d := (braidFilteredModel b).transferred
  show (c.nodes.map c.degree).length = 1
  rw [List.length_map]
  let encode (v : Vector c.Index) : Bool :=
    transferredCoefficient b (Quotient.mk _ ⟨v, vanishes v⟩)
  have injective : Function.Injective encode := by
    intro v w h
    let hv : d.Homology := Quotient.mk _ ⟨v, vanishes v⟩
    let hw : d.Homology := Quotient.mk _ ⟨w, vanishes w⟩
    have eq : hv = hw := (transferredClass_coefficient b knot hv).symm.trans
      ((congrArg (transferredClass b) h).trans (transferredClass_coefficient b knot hw))
    obtain ⟨z, boundary⟩ := Quotient.exact eq
    change d.d z = add v w at boundary
    rw [vanishes z] at boundary
    funext x
    have hx : false = (v x ^^ w x) := congrFun boundary x
    cases hv : v x <;> cases hw : w x <;> simp_all
  cases hn : c.nodes with
  | nil =>
    have allEqual (x y : d.Cycle) : x = y := by
      apply Subtype.ext
      funext a
      have member := c.complete a
      simp [hn] at member
    have equal : transferredClass b false = transferredClass b true := by
      refine Quotient.inductionOn₂ (transferredClass b false) (transferredClass b true) (fun x y => ?_)
      exact congrArg (Quotient.mk _) (allEqual x y)
    have cmp := congrArg (transferredCoefficient b) equal
    simp only [transferredCoefficient_class] at cmp
    contradiction
  | cons s rest =>
    cases rest with
    | nil => rfl
    | cons t rest =>
      have nd := hn ▸ c.nodup
      have ne : s ≠ t := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)
      have a : zero ≠ (basis s : Vector c.Index) := by
        intro eq
        have h := congrFun eq s
        simp [zero,basis] at h
      have f : zero ≠ (basis t : Vector c.Index) := by
        intro eq
        have h := congrFun eq t
        simp [zero,basis] at h
      have g : (basis s : Vector c.Index) ≠ basis t := by
        intro eq
        have h := congrFun eq t
        simp [basis,ne] at h
      cases hz : encode zero <;> cases hs : encode (basis s) <;> cases ht : encode (basis t) <;>
        first | exact (a (injective (hz.trans hs.symm))).elim
              | exact (f (injective (hz.trans ht.symm))).elim
              | exact (g (injective (hs.trans ht.symm))).elim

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
