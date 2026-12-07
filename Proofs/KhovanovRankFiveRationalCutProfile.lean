import Proofs.KhovanovRankFiveMirrorComparison

/-! The rational upper cuts in the positively oriented width-four
discrepancy are acyclic exactly away from the free generator and
the two crossing pivot pairs. -/

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State states mem_states states_nodup)
open RationalFiltration (AcyclicAbove Filtered PolynomialPivotDegrees rankEuler_append)
open RationalHomology (Complex)
open Reduction (homologyDegrees positiveAmbiguousWidthFourTable)

private theorem positive_table_quantum (g : Int × Int) (member : g ∈ positiveAmbiguousWidthFourTable) :
    g.2 = 0 ∨ g.2 = 2 ∨ g.2 = 6 := by
  have values : ∀ a ∈ positiveAmbiguousWidthFourTable, a.2 = 0 ∨ a.2 = 2 ∨ a.2 = 6 :=
    by decide +kernel
  exact values g member

private theorem positive_table_degree_at_zero (g : Int × Int) (member : g ∈ positiveAmbiguousWidthFourTable)
    (qZero : g.2 = 0) : g = (0,0) := by
  have degrees : ∀ a ∈ positiveAmbiguousWidthFourTable, a.2 = 0 → a = (0,0) :=
    by decide +kernel
  exact degrees g member qZero

/-- At the positive exceptional table and rational level zero, the
rational upper complex is acyclic at cutoffs one and two and above
six. A cutoff from three through six separates both pivot pairs. -/
theorem rank_five_positive_rational_upper_cut_acyclic_iff (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (table : (homologyDegrees b).Perm positiveAmbiguousWidthFourTable)
    (ten : (unreducedComplex b.word).HasRank 10)
    (level : rationalCanonicalLevel b knot = 0) (cutoff : Int) :
    AcyclicAbove (fun s : State b.word => s.bidegree.2) (specializedDifferential b.word) cutoff ↔
      cutoff = 1 ∨ cutoff = 2 ∨ 6 < cutoff := by
  have length : (homologyDegrees b).length = 5 := table.length_eq.trans (by decide)
  have reducedRank : (reducedComplex b.word).HasRank (homologyDegrees b).length :=
    reduced_rank_eq_modTwo_of_unreduced_max b knot (by rwa [length])
  obtain ⟨decomposition⟩ := exists_concreteFilteredDecomposition b.word
  obtain ⟨r,m,powers,grades,grading,filtration,cut,positive,_,_,_⟩ :=
    decomposition.homologyCoordinates_with_upper_cut (states b.word) mem_states (states_nodup b.word)
      specializedDifferential_preserves specializedDifferential_square (fun s => s.bidegree.1)
  obtain ⟨euler,_,⟨leading⟩,⟨specialized⟩⟩ := grading specializedDifferential_graded
  have degree : (fun s : State b.word => (s.bidegree.1, 2 * sliceWeight s)) = State.bidegree := by
    funext s
    apply Prod.ext
    · rfl
    · change 2 * (s.bidegree.2 / 2) = s.bidegree.2
      have := Reduction.state_quantum_even b knot s
      omega
  have weight (s : State b.word) : 2 * sliceWeight s = s.bidegree.2 :=
    congrArg Prod.snd (congrFun degree s)
  let ordinary := (leadingBasis_toReduced leading).changeDegree degree
  have inTable (q : Int × Int) (hq : q ∈ grades.table) : q ∈ positiveAmbiguousWidthFourTable :=
    table.mem_iff.mp (mem_homologyDegrees_of_rational_degree b reducedRank q ((ordinary.mem_table_iff q).mp hq))
  have freeSize : grades.free.length = 1 := by
    have rank := Complex.rank_eq specialized.hasRank (specialized_hasRank_one b knot)
    rwa [List.length_map] at rank
  obtain ⟨g,free⟩ := List.length_eq_one_iff.mp freeSize
  have gIn : g ∈ positiveAmbiguousWidthFourTable := by
    apply inTable
    exact List.mem_append_left _ (free ▸ List.mem_cons_self (a := g))
  have gZero : g = (0,0) := by
    apply positive_table_degree_at_zero g gIn
    have below : g.2 < 2 := by
      apply Int.lt_of_not_ge
      intro high
      obtain ⟨z,support,nonzero⟩ := (filtration 1).mpr ⟨g,free ▸ List.mem_cons_self,high⟩
      have above : rationalCanonicalClassAbove b 2 := by
        refine ⟨z,fun t ht => support t ?_,nonzero⟩
        change t.bidegree.2 < 2 at ht
        have := weight t
        omega
      have two := (rationalCanonicalClassAbove_iff b knot 2).mp above
      omega
    rcases positive_table_quantum g gIn with h | h | h <;> omega
  rw [gZero] at free
  let pairs := (List.ofFn fun i : Fin m => [grades.source i, grades.target i]).flatten
  have listed : grades.table = grades.free ++ pairs := rfl
  have includes (i : Fin m) : grades.source i ∈ pairs ∧ grades.target i ∈ pairs := by
    have listMem : [grades.source i, grades.target i] ∈ List.ofFn (fun j => [grades.source j, grades.target j]) :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    exact ⟨List.mem_flatten.mpr ⟨_,listMem,by simp⟩,List.mem_flatten.mpr ⟨_,listMem,by simp⟩⟩
  have inPairs (a : Int × Int) (member : a ∈ pairs) : a ∈ positiveAmbiguousWidthFourTable :=
    inTable a (listed.symm ▸ List.mem_append_right grades.free member)
  have eulerOne : rankEulerCoefficient grades.table 0 = 1 := by
    rw [← euler 0, degree, ConcreteCube.states_euler, congrFun ((jonesCoefficient_eq_one_iff b).mp unit) 0]
    rfl
  have pairEuler : rankEulerCoefficient pairs 0 = 0 := by
    rw [listed, rankEuler_append, free] at eulerOne
    have one : rankEulerCoefficient [(0,0)] 0 = 1 := by decide
    omega
  have noOdd : parityRank pairs 0 1 = 0 := by
    apply List.countP_eq_zero.mpr
    intro a ha parity
    simp only [Bool.and_eq_true,beq_iff_eq] at parity
    have deg := positive_table_degree_at_zero a (inPairs a ha) parity.1
    have wrong := congrArg Prod.fst deg
    omega
  have pairsAbove (a : Int × Int) (member : a ∈ pairs) : a.2 ≠ 0 := by
    intro atZero
    have deg := positive_table_degree_at_zero a (inPairs a member) atZero
    have found : 0 < parityRank pairs 0 0 := List.countP_pos_iff.mpr ⟨a,member,by rw [deg]; decide⟩
    unfold rankEulerCoefficient at pairEuler
    rw [noOdd] at pairEuler
    omega
  have endpoints (i : Fin m) : (grades.source i).2 = 2 ∧ (grades.target i).2 = 6 := by
    have ⟨sourceMem,targetMem⟩ := includes i
    have source := positive_table_quantum _ (inPairs _ sourceMem)
    have target := positive_table_quantum _ (inPairs _ targetMem)
    have noSourceZero := pairsAbove _ sourceMem
    have noTargetZero := pairsAbove _ targetMem
    have rise : (grades.target i).2 = (grades.source i).2 + 2 * (powers i : Int) := rfl
    have gap := positive i
    rcases source with s | s | s <;> rcases target with t | t | t <;> omega
  have somePair : 0 < m := by
    have size := Complex.rank_eq ordinary.hasRank reducedRank
    rw [length] at size
    cases m with
    | zero =>
      have nilPairs : pairs = [] := by simp [pairs]
      rw [listed,free,nilPairs] at size
      simp at size
    | succ m => omega
  have atWeight (z : State b.word → Rat) :
      Filtered (fun t => t.bidegree.2) cutoff z ↔ Filtered sliceWeight ((cutoff + 1) / 2) z := by
    constructor
    · intro high t below
      apply high t
      change sliceWeight t < (cutoff + 1) / 2 at below
      change t.bidegree.2 < cutoff
      have := weight t
      omega
    · intro high t below
      apply high t
      change t.bidegree.2 < cutoff at below
      change sliceWeight t < (cutoff + 1) / 2
      have := weight t
      omega
  have cutWeight :
      AcyclicAbove (fun t : State b.word => t.bidegree.2) (specializedDifferential b.word) cutoff ↔
        AcyclicAbove sliceWeight (specializedDifferential b.word) ((cutoff + 1) / 2) := by
    unfold AcyclicAbove
    simp only [atWeight]
  rw [cutWeight,cut,free]
  constructor
  · rintro ⟨freeBelow,noCrossing⟩
    have low := freeBelow (0,0) List.mem_cons_self
    have move := noCrossing ⟨0,somePair⟩
    rw [(endpoints ⟨0,somePair⟩).1,(endpoints ⟨0,somePair⟩).2] at move
    change 0 < 2 * ((cutoff + 1) / 2) at low
    omega
  · intro acyclic
    refine ⟨?_,?_⟩
    · intro h member
      have eq : h = (0,0) := List.mem_singleton.mp member
      rw [eq]
      change 0 < 2 * ((cutoff + 1) / 2)
      omega
    · intro i below
      rw [(endpoints i).1] at below
      rw [(endpoints i).2]
      omega

/-- In the narrow rank-five setting, the fields disagree exactly
when one orientation has a rationally acyclic upper cut at degree
two containing the binary canonical class. -/
theorem rank_five_width_four_discrepancy_iff_acyclic_upper_cut (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (rank : (homologyDegrees b).length = 5) (ten : (unreducedComplex b.word).HasRank 10)
    (lo : Int) (bounds : ∀ g ∈ homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4) :
    (¬ ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p) ↔
      ∃ (c : Braid), (c = b ∨ c = MirrorCube.mirror b) ∧ Reduction.canonicalClassAbove c 2 ∧
        AcyclicAbove (fun s : State c.word => s.bidegree.2) (specializedDifferential c.word) 2 := by
  constructor
  · intro differs
    obtain ⟨c,knotC,oriented,unitC,tenC,table,level,threshold,_,_⟩ :=
      (rank_five_width_four_discrepancy_iff_positive_orientation b knot unit rank ten lo bounds).mp differs
    exact ⟨c,oriented,(threshold 2).mpr (Int.le_refl _),
      (rank_five_positive_rational_upper_cut_acyclic_iff c knotC unitC table tenC level 2).mpr (.inr (.inl rfl))⟩
  · rintro ⟨c,oriented,binary,acyclic⟩ agrees
    have rational : rationalCanonicalClassAbove c 2 := by
      rcases oriented with same | mirrored
      · subst c
        exact (agrees 2).mp binary
      · subst c
        exact ((rational_modTwo_agreement_mirror b knot).mpr agrees 2).mp binary
    obtain ⟨z,high,nonzero⟩ := rational
    obtain ⟨v,_,boundary⟩ := acyclic z.val high z.property
    exact nonzero (((specializedComplex c.word).classOf_eq_zero_iff z).mpr ⟨v,boundary⟩)

end Jones.Khovanov.RationalBarNatan
