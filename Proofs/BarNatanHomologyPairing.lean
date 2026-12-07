import Proofs.KhovanovRisingReduction
import Proofs.BarNatanOnHomology

/-!
# Pairing the ordinary reduced homology degrees of a knot

After the ordinary pivots, cancel minimum-gap entries of the transferred
Bar–Natan differential. Its rank-one homology leaves a single basis
degree. Every other degree belongs to a rising pair, counted with
multiplicity.
-/

namespace Jones.Khovanov.Reduction

open Pivot ConcreteCube

/-- The cached Bar–Natan differential on the certified ordinary basis
is a rising complex with initial quantum gap at least two. -/
def braidRisingComplex (b : Braid) : RisingComplex :=
  let c := (braidNormalForm b).terminal
  let d := homologyDeformation b
  { Index := c.Index
    indexDecEq := inferInstance
    nodes := c.nodes
    complete := c.complete
    nodup := c.nodup
    total := d.total
    degree := c.degree
    columns := d.columns
    columns_correct := d.columns_correct
    minimumShift := 2
    minimumShift_pos := Int.le_refl _
    rises := fun s t h => by
      obtain ⟨adjacent, shifts⟩ := homologyDeformation_rises b h
      refine ⟨adjacent, ?_⟩
      change 2 ≤ ((braidNormalForm b).terminal.degree t).2 - ((braidNormalForm b).terminal.degree s).2
      omega }

def braidPairing (b : Braid) : RisingComplex.NormalForm (braidRisingComplex b) :=
  (braidRisingComplex b).reduce

theorem braidPairing_rank (b : Braid) (knot : IsKnot b) :
    (braidPairing b).terminal.nodes.length = 1 := by
  let reduction := braidPairing b
  let terminal := reduction.terminal
  let encode (x : terminal.total.Homology) := homologyDeformationCoefficient b (reduction.lift x)
  let decode (a : Bool) : terminal.total.Homology := reduction.lower (homologyDeformationClass b a)
  have left (a : Bool) : encode (decode a) = a :=
    (congrArg (homologyDeformationCoefficient b) (reduction.lift_lower (homologyDeformationClass b a))).trans
      (homologyDeformationCoefficient_class b a)
  have right (x : terminal.total.Homology) : decode (encode x) = x :=
    (congrArg reduction.lower (homologyDeformationClass_coefficient b knot (reduction.lift x))).trans
      (reduction.lower_lift x)
  exact length_eq_one_of_zero_and_boolean_homology terminal.nodes terminal.complete terminal.nodup
    terminal.total reduction.zeroDifferential encode decode left right

/-- The entire ordinary homology degree list consists of the recorded
rising pairs and a single remaining bidegree. -/
theorem homologyDegrees_pairing (b : Braid) (knot : IsKnot b) :
    ∃ survivor : Int × Int,
      (homologyDegrees b).Perm ((braidPairing b).pairs.flatMap RisingPair.degrees ++ [survivor]) := by
  let terminal := (braidPairing b).terminal
  have size : terminal.degreeTable.length = 1 := by
    simpa [RisingComplex.degreeTable] using braidPairing_rank b knot
  obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp size
  refine ⟨g, ?_⟩
  have perm := (braidPairing b).degrees
  change (homologyDegrees b).Perm ((braidPairing b).pairs.flatMap RisingPair.degrees ++ terminal.degreeTable) at perm
  simpa only [hg] using perm

private theorem zero_class_coefficient (b : Braid) :
    BarNatanFiltered.canonicalCoefficient b (BarNatanFiltered.complex b.word).zeroClass = false := by
  have zeroImage : BarNatanFiltered.toIdempotent (BarNatanFiltered.complex b.word).zeroClass =
      (BarNatan.complex b.word).zeroClass := by
    change Quotient.mk (BarNatan.complex b.word).homologySetoid
      ⟨BarNatanBasisChange.changeCube zero, _⟩ = Quotient.mk _ ⟨zero, _⟩
    apply congrArg (Quotient.mk (BarNatan.complex b.word).homologySetoid)
    exact Subtype.ext (BarNatanBasisChange.changeCube_zero _)
  unfold BarNatanFiltered.canonicalCoefficient
  rw [zeroImage]
  rfl

private theorem singleton_classFiltered [DecidableEq α] (d : Complex α) (degree : α → Int)
    (s : α) (only : ∀ a, a = s) {h : d.Homology} (nonzero : h ≠ d.zeroClass) (q : Int) :
    d.classFiltered degree q h ↔ q ≤ degree s := by
  constructor
  · intro ⟨v, eq, filtered⟩
    by_cases h : q ≤ degree s
    · exact h
    · have off : v.val = zero := by
        funext a
        exact filtered a (by rw [only a]; omega)
      apply False.elim
      apply nonzero
      rw [← eq, Complex.zeroClass]
      exact congrArg (Quotient.mk d.homologySetoid) (Subtype.ext off)
  · intro cutoff
    refine Quotient.inductionOn h (fun v => ?_)
    exact ⟨v, rfl, fun a below => False.elim (by rw [only a] at below; omega)⟩

/-- The remaining generator is in homological degree zero. Its
quantum degree is the canonical Bar–Natan filtration threshold. -/
theorem homologyDegrees_pairing_canonical (b : Braid) (knot : IsKnot b) :
    ∃ q : Int,
      (homologyDegrees b).Perm ((braidPairing b).pairs.flatMap RisingPair.degrees ++ [(0,q)]) ∧
      ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
        (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q := by
  let transfer := braidTransfer b
  let reduction := braidPairing b
  let terminal := reduction.terminal
  let canonical := BarNatanFiltered.classOfCoefficient b true
  let image := reduction.lower (transfer.lower canonical)
  obtain ⟨s, singleton⟩ := List.length_eq_one_iff.mp (braidPairing_rank b knot)
  have only (a : terminal.Index) : a = s := by
    have mem := terminal.complete a
    change terminal.nodes = [s] at singleton
    rw [singleton] at mem
    exact List.mem_singleton.mp mem
  have different : canonical ≠ (BarNatanFiltered.complex b.word).zeroClass := by
    intro eq
    have bad := (BarNatanFiltered.canonicalCoefficient_classOfCoefficient b true).symm.trans
      ((congrArg (BarNatanFiltered.canonicalCoefficient b) eq).trans (zero_class_coefficient b))
    contradiction
  have imageZero : reduction.lower (transfer.lower (BarNatanFiltered.complex b.word).zeroClass) =
      terminal.total.zeroClass :=
    (congrArg reduction.lower transfer.lower_zero).trans reduction.lower_zero
  have invert (h : (BarNatanFiltered.complex b.word).Homology) :
      transfer.lift (reduction.lift (reduction.lower (transfer.lower h))) = h :=
    (congrArg transfer.lift (reduction.lift_lower (transfer.lower h))).trans (transfer.lift_lower h)
  have imageNonzero : image ≠ terminal.total.zeroClass := by
    intro he
    apply different
    exact (invert canonical).symm.trans ((congrArg (fun v => transfer.lift (reduction.lift v))
      (he.trans imageZero.symm)).trans (invert _))
  have homologicalBound (weight : Int) : 0 ≤ weight * (terminal.degree s).1 := by
    apply (singleton_classFiltered terminal.total (fun t => weight * (terminal.degree t).1)
      s only imageNonzero 0).mp
    exact reduction.lower_homological weight (transfer.lower_homological weight
      (BarNatanFiltered.canonical_class_homologicalFiltered b knot weight))
  have homologicalZero : (terminal.degree s).1 = 0 := by
    have lower := homologicalBound 1
    have upper := homologicalBound (-1)
    simp only [Int.one_mul, Int.neg_mul] at lower upper
    omega
  refine ⟨(terminal.degree s).2, ?_, ?_⟩
  · have perm := reduction.degrees
    change (homologyDegrees b).Perm (reduction.pairs.flatMap RisingPair.degrees ++ terminal.degreeTable) at perm
    have hdegrees : terminal.degreeTable = [terminal.degree s] := by
      unfold RisingComplex.degreeTable
      rw [singleton]
      rfl
    have survivor : terminal.degree s = (0, (terminal.degree s).2) := Prod.ext homologicalZero rfl
    rwa [hdegrees, survivor] at perm
  · intro q
    rw [← singleton_classFiltered terminal.total (fun t => (terminal.degree t).2) s only imageNonzero q]
    constructor
    · exact fun h => reduction.lower_filtered (transfer.lower_filtered h)
    · intro h
      have atStart := transfer.lift_filtered (reduction.lift_filtered h)
      exact (congrArg ((braidDeformation b).total.classFiltered (fun s => s.bidegree.2) q)
        (invert canonical)).mp atStart

/-- The survivor's quantum degree is the filtration degree of the
nonzero Bar–Natan class for the given braid. -/
theorem homologyDegrees_pairing_filtered (b : Braid) (knot : IsKnot b) :
    ∃ survivor : Int × Int,
      (homologyDegrees b).Perm ((braidPairing b).pairs.flatMap RisingPair.degrees ++ [survivor]) ∧
      ∀ q, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) q
        (BarNatanFiltered.classOfCoefficient b true) ↔ q ≤ survivor.2 := by
  obtain ⟨q, perm, filtered⟩ := homologyDegrees_pairing_canonical b knot
  exact ⟨(0,q), perm, filtered⟩

private theorem flatMap_degrees_length (pairs : List RisingPair) :
    (pairs.flatMap RisingPair.degrees).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p tail ih => simp [RisingPair.degrees, ih]; omega

theorem homologyDegrees_length_eq_pairs (b : Braid) (knot : IsKnot b) :
    (homologyDegrees b).length = 2 * (braidPairing b).pairs.length + 1 := by
  obtain ⟨_, perm⟩ := homologyDegrees_pairing b knot
  simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, flatMap_degrees_length]
    using perm.length_eq

private theorem eulerOfPerm {a b : BigradedBasis} (perm : a.Perm b) (q : Int) :
    rankEulerCoefficient a q = rankEulerCoefficient b q := by
  unfold rankEulerCoefficient parityRank
  rw [perm.countP_eq, perm.countP_eq]

private theorem euler_of_single_quantum (a b c : Int × Int) (other : b.2 ≠ a.2) (last : c.2 ≠ a.2) :
    rankEulerCoefficient [a,b,c] a.2 ≠ 0 := by
  by_cases parity : a.1 % 2 = 0
  · simp [rankEulerCoefficient, parityRank, other, last, parity]
  · have odd : a.1 % 2 = 1 := by omega
    simp [rankEulerCoefficient, parityRank, other, last, odd]

/-- Rank three with unit Jones forces the absolute filtration degree
of the nonzero Bar–Natan class to be the gap of its unique pivot. -/
theorem canonical_filtration_gap_of_rank_three (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 3) :
    ∃ p : RisingPair, ∃ q : Int, (braidPairing b).pairs = [p] ∧
      (q = p.gap ∨ q = -p.gap) ∧ (q ≤ -2 ∨ 2 ≤ q) ∧
      ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
        (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q := by
  obtain ⟨survivor, pairing, supported⟩ := homologyDegrees_pairing_filtered b knot
  have pairCount : (braidPairing b).pairs.length = 1 := by
    have h := homologyDegrees_length_eq_pairs b knot
    omega
  obtain ⟨p, only⟩ := List.length_eq_one_iff.mp pairCount
  have degrees : (homologyDegrees b).Perm [p.source,p.target,survivor] := by
    simpa [only, RisingPair.degrees] using pairing
  have euler (q : Int) : rankEulerCoefficient (homologyDegrees b) q = oneCoefficient q :=
    (homology_euler b q).trans (congrFun ((jonesCoefficient_eq_one_iff b).mp unit) q)
  have rise := p.quantum
  have location (a other : Int × Int) (perm : (homologyDegrees b).Perm [a,other,survivor])
      (different : other.2 ≠ a.2) : a.2 = 0 ∨ a.2 = survivor.2 := by
    by_cases atZero : a.2 = 0
    · exact .inl atZero
    · apply Or.inr
      apply Classical.byContradiction
      intro notSurvivor
      exact euler_of_single_quantum a other survivor different (fun eq => notSurvivor eq.symm)
        ((eulerOfPerm perm a.2).symm.trans ((euler a.2).trans (by simp [oneCoefficient, atZero])))
  have source := location p.source p.target degrees (by omega)
  have target := location p.target p.source (degrees.trans (.swap _ _ _)) (by omega)
  refine ⟨p, survivor.2, only, ?_, ?_, supported⟩
  · unfold RisingPair.gap
    omega
  · omega

end Jones.Khovanov.Reduction
