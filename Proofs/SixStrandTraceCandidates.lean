import Proofs.SixStrandTripledGenerator
import Proofs.SixExcessOverlapReduction
import Proofs.SixStrandMatchingTrace
import Proofs.BraidMirror
import Proofs.ThreeStrandDetection

/-!
# Signed six-strand candidates at six excess crossings
-/

namespace Jones.AdjacentProjection

private def signAssignments : (n : Nat) → List (Fin n → Sign)
  | 0 => [Fin.elim0]
  | n+1 => (signAssignments n).flatMap fun f => [Fin.cases .positive f,Fin.cases .negative f]

private theorem mem_signAssignments (f : Fin n → Sign) : f ∈ signAssignments n := by
  induction n with
  | zero =>
    have eq : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
    rw [eq]
    exact List.mem_cons_self
  | succ n ih =>
    let tail := fun i : Fin n => f i.succ
    have eq : Fin.cases (f 0) tail = f := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [tail]
    apply List.mem_flatMap.mpr
    refine ⟨tail,ih tail,?_⟩
    rw [← eq]
    cases f 0 <;> simp

private def signedShape (j : Fin 5) (s : Sign) (order : List (Fin 5))
    (first last : Fin 5 → Sign) : BraidWord 5 :=
  ⟨j,s⟩ :: (signedWord first order ++ signedWord last order)

private abbrev oppositePair (outer inner : Fin 5) (first last : Fin 5 → Sign) : Prop :=
  first outer = last outer ∧ first inner = (first outer).flip ∧ last inner = (first outer).flip

private def boundaryCheck (j : Fin 5) (first last : Fin 5 → Sign) : Bool :=
  decide ((2 ≤ j.val → oppositePair 0 1 first last) ∧ (j.val ≤ 2 → oppositePair 4 3 first last))

private theorem order_mem_of_shape (shape : Fin 5 × List (Fin 5)) (listed : shape ∈ sixStrandPassShapes) :
    shape.2 ∈ fiveGapOrders := by
  have shapes := (List.mem_filter.mp listed).1
  obtain ⟨i,_,member⟩ := List.mem_flatMap.mp shapes
  obtain ⟨rep,known,eq⟩ := List.mem_map.mp member
  exact (congrArg Prod.snd eq) ▸ known

private theorem signedShape_length (j : Fin 5) (s : Sign) (order : List (Fin 5))
    (first last : Fin 5 → Sign) (listed : (j,order) ∈ sixStrandPassShapes) :
    (signedShape j s order first last).length = 11 := by
  have check : fiveGapOrders.all (fun order => order.length == 5) = true := by decide +kernel
  have length := beq_iff_eq.mp (List.all_eq_true.mp check _ (order_mem_of_shape _ listed))
  simp [signedShape,signedWord,length]

/-- The signings that satisfy the doubled boundary constraints after
using mirror symmetry to make the leading crossing positive. -/
def sixStrandSignings : List (BraidWord 5) :=
  sixStrandPassShapes.flatMap fun (j,order) =>
    (signAssignments 5).flatMap fun first =>
      ((signAssignments 5).filter (boundaryCheck j first)).map
        (signedShape j .positive order first)

/-- The signings that also pass the exact integer trace at two. -/
def sixStrandTraceCandidates : List (BraidWord 5) :=
  sixStrandSignings.filter fun w => TL₆.integerTrace w == TL₆.unitTraceTarget w

private theorem opposite_or_narrow (j : Fin 5) (order : List (Fin 5)) (first last : Fin 5 → Sign)
    (once : ∀ i : Fin 5, order.count i = 1) (outer inner : Fin 5)
    (apartOuter : outer ≠ j) (apartInner : inner ≠ j)
    (adjacent : outer.val+1 = inner.val ∨ inner.val+1 = outer.val)
    (neighbor : ∀ i : Fin 5, outer.val+1 = i.val ∨ i.val+1 = outer.val → i = inner)
    (knot : IsKnot ⟨5,signedShape j .positive order first last⟩) :
    (∃ small : Braid, small.gaps+1 = 5 ∧
      small.word.length+1 = (signedShape j .positive order first last).length ∧
      MarkovEquivalent ⟨5,signedShape j .positive order first last⟩ small) ∨
      oppositePair outer inner first last := by
  let word := signedShape j .positive order first last
  have twice (i : Fin 5) (different : i ≠ j) : (word.map Crossing.index).count i = 2 := by
    simp [word,signedShape,List.count_cons_of_ne different.symm,List.count_append,once]
  rcases BoundaryDouble.collapse_or_opposite_signs ⟨5,word⟩ knot outer inner adjacent neighbor
    (twice outer apartOuter) (twice inner apartInner) with narrow | ⟨s,outerSign,innerSign⟩
  · exact .inl narrow
  have listed (i : Fin 5) : i ∈ order := List.count_pos_iff.mp (by rw [once i]; decide)
  have firstMem (i : Fin 5) : (⟨i,first i⟩ : Crossing 5) ∈ word :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (listed i)))
  have lastMem (i : Fin 5) : (⟨i,last i⟩ : Crossing 5) ∈ word :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (listed i)))
  have hFirst : first outer = s := outerSign _ (firstMem outer) rfl
  have hLast : last outer = s := outerSign _ (lastMem outer) rfl
  have iFirst : first inner = s.flip := innerSign _ (firstMem inner) rfl
  have iLast : last inner = s.flip := innerSign _ (lastMem inner) rfl
  exact .inr ⟨hFirst.trans hLast.symm,iFirst.trans (congrArg Sign.flip hFirst).symm,
    iLast.trans (congrArg Sign.flip hFirst).symm⟩

private theorem positiveShape_candidate_or_narrow (j : Fin 5) (order : List (Fin 5))
    (listed : (j,order) ∈ sixStrandPassShapes) (first last : Fin 5 → Sign)
    (knot : IsKnot ⟨5,signedShape j .positive order first last⟩)
    (unit : jonesCoefficient ⟨5,signedShape j .positive order first last⟩ = oneCoefficient) :
    (∃ small : Braid, small.gaps+1 = 5 ∧
      small.word.length+1 = (signedShape j .positive order first last).length ∧
      MarkovEquivalent ⟨5,signedShape j .positive order first last⟩ small) ∨
      signedShape j .positive order first last ∈ sixStrandTraceCandidates := by
  classical
  let word := signedShape j .positive order first last
  by_cases narrow : ∃ small : Braid, small.gaps+1 = 5 ∧ small.word.length+1 = word.length ∧
      MarkovEquivalent ⟨5,word⟩ small
  · exact .inl narrow
  have orderListed := order_mem_of_shape (j,order) listed
  have once := fiveGapOrders_count order orderListed
  have left (h : 2 ≤ j.val) : oppositePair 0 1 first last := by
    have out : (0 : Fin 5) ≠ j := by
      intro eq
      have vals := congrArg Fin.val eq
      change 0 = j.val at vals
      omega
    have inner : (1 : Fin 5) ≠ j := by
      intro eq
      have vals := congrArg Fin.val eq
      change 1 = j.val at vals
      omega
    have only (i : Fin 5) (near : (0 : Fin 5).val+1 = i.val ∨ i.val+1 = (0 : Fin 5).val) : i = 1 := by
      apply Fin.ext
      change i.val = 1
      change 1 = i.val ∨ i.val+1 = 0 at near
      omega
    exact (opposite_or_narrow j order first last once 0 1 out inner (by decide) only knot).resolve_left narrow
  have right (h : j.val ≤ 2) : oppositePair 4 3 first last := by
    have out : (4 : Fin 5) ≠ j := by
      intro eq
      have vals := congrArg Fin.val eq
      change 4 = j.val at vals
      omega
    have inner : (3 : Fin 5) ≠ j := by
      intro eq
      have vals := congrArg Fin.val eq
      change 3 = j.val at vals
      omega
    have only (i : Fin 5) (near : (4 : Fin 5).val+1 = i.val ∨ i.val+1 = (4 : Fin 5).val) : i = 3 := by
      apply Fin.ext
      change i.val = 3
      change 5 = i.val ∨ i.val+1 = 4 at near
      have := i.isLt
      omega
    exact (opposite_or_narrow j order first last once 4 3 out inner (by decide) only knot).resolve_left narrow
  have boundary : boundaryCheck j first last = true := by
    unfold boundaryCheck
    exact decide_eq_true ⟨left,right⟩
  have mem : word ∈ sixStrandSignings :=
    List.mem_flatMap.mpr ⟨(j,order),listed,List.mem_flatMap.mpr
      ⟨first,mem_signAssignments first,List.mem_map_of_mem
        (List.mem_filter.mpr ⟨mem_signAssignments last,boundary⟩)⟩⟩
  exact .inr (List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (TL₆.integerTrace_eq_target_of_unit word unit)⟩)

private theorem signedShape_mirror (j : Fin 5) (s : Sign) (order : List (Fin 5))
    (first last : Fin 5 → Sign) :
    (⟨5,signedShape j s order first last⟩ : Braid).mirror =
      ⟨5,signedShape j s.flip order (fun i => (first i).flip) (fun i => (last i).flip)⟩ := by
  simp [Braid.mirror,Crossing.mirror,signedShape,signedWord,List.map_append,List.map_map,Function.comp_def]

private theorem mirror_knot (b : Braid) (knot : IsKnot b) : IsKnot b.mirror := by
  apply (ClosurePermutation.isKnot_iff_singleCycle _).mpr
  rw [Braid.indices_mirror]
  exact (ClosurePermutation.isKnot_iff_singleCycle _).mp knot

private theorem mirror_unit (b : Braid) (unit : jonesCoefficient b = oneCoefficient) :
    jonesCoefficient b.mirror = oneCoefficient := by
  obtain ⟨n,w⟩ := b
  funext e
  change jonesCoefficient ⟨n,w.map fun c => ⟨c.index,c.sign.flip⟩⟩ e = oneCoefficient e
  rw [ThreeStrand.jonesCoefficient_mirror,unit]
  simp [oneCoefficient]

private theorem shape_candidate_or_narrow (j : Fin 5) (s : Sign) (order : List (Fin 5))
    (listed : (j,order) ∈ sixStrandPassShapes) (first last : Fin 5 → Sign)
    (knot : IsKnot ⟨5,signedShape j s order first last⟩)
    (unit : jonesCoefficient ⟨5,signedShape j s order first last⟩ = oneCoefficient) :
    let b : Braid := ⟨5,signedShape j s order first last⟩
    (∃ small : Braid, small.gaps+1 = 5 ∧ small.word.length+1 = b.word.length ∧
      MarkovEquivalent b small) ∨ ∃ v ∈ sixStrandTraceCandidates,
      MarkovEquivalent b ⟨5,v⟩ ∨ MarkovEquivalent b.mirror ⟨5,v⟩ := by
  let word := signedShape j s order first last
  let b : Braid := ⟨5,word⟩
  change (∃ small : Braid, small.gaps+1 = 5 ∧ small.word.length+1 = word.length ∧
    MarkovEquivalent b small) ∨ ∃ v ∈ sixStrandTraceCandidates,
      MarkovEquivalent b ⟨5,v⟩ ∨ MarkovEquivalent b.mirror ⟨5,v⟩
  cases s with
  | positive =>
    rcases positiveShape_candidate_or_narrow j order listed first last knot unit with narrow | member
    · exact .inl narrow
    · exact .inr ⟨word,member,.inl (.refl _)⟩
  | negative =>
    let f := fun i => (first i).flip
    let g := fun i => (last i).flip
    let positive := signedShape j .positive order f g
    have eq : b.mirror = ⟨5,positive⟩ := signedShape_mirror j .negative order first last
    have positiveKnot := eq ▸ mirror_knot b knot
    have positiveUnit := eq ▸ mirror_unit b unit
    rcases positiveShape_candidate_or_narrow j order listed f g positiveKnot positiveUnit with narrow | member
    · obtain ⟨small,gaps,size,move⟩ := narrow
      have mirrored : MarkovEquivalent b.mirror small := eq.symm ▸ move
      have sameSize : b.mirror.word.length = word.length := List.length_map _
      change small.word.length+1 = positive.length at size
      rw [eq] at sameSize
      refine .inl ⟨small.mirror,gaps,?_,by simpa only [Braid.mirror_mirror] using mirrored.mirror⟩
      exact (congrArg (· + 1) (List.length_map _)).trans (size.trans sameSize)
    · exact .inr ⟨positive,member,.inr (eq ▸ .refl _)⟩

/-- Every remaining six-strand word narrows, or its closure or mirror
has a representative in the list of exact trace candidates. -/
theorem six_strand_trace_cover (w : BraidWord 5) (knot : IsKnot ⟨5,w⟩)
    (length : w.length = 11)
    (repeated : ∀ i : Fin 5, (w.map Crossing.index).count i ≥ 2)
    (unseparated : ∀ split : Nat, 0 < split ∧ split < 5 → ¬ OverlapPartition.SeparatedAt split w)
    (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) :
    (∃ small : Braid, small.gaps+1 = 5 ∧ small.word.length ≤ 10 ∧ MarkovEquivalent ⟨5,w⟩ small) ∨
      ∃ v ∈ sixStrandTraceCandidates, MarkovEquivalent ⟨5,w⟩ ⟨5,v⟩ ∨
        MarkovEquivalent (⟨5,w⟩ : Braid).mirror ⟨5,v⟩ := by
  obtain ⟨j,s,order,first,last,listed,move⟩ :=
    six_strand_one_crossing_and_two_passes w knot length repeated unseparated
  rcases shape_candidate_or_narrow j s order listed first last
      (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit) with
    narrow | ⟨v,member,equivalent | equivalent⟩
  · obtain ⟨small,gaps,size,reduce⟩ := narrow
    change small.word.length+1 = (signedShape j s order first last).length at size
    rw [signedShape_length j s order first last listed] at size
    exact .inl ⟨small,gaps,by omega,move.trans reduce⟩
  · exact .inr ⟨v,member,.inl (move.trans equivalent)⟩
  · exact .inr ⟨v,member,.inr (move.mirror.trans equivalent)⟩

end Jones.AdjacentProjection

namespace Jones

open AdjacentProjection OverlapPartition

/-- At six excess crossings, it suffices to handle the five-strand
words with no separated seam and the signed six-strand trace candidates. -/
theorem reduce_six_excess_to_five_or_trace_candidates (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 6) :
    IsUnknot b ∨
    (∃ w : BraidWord 4, MarkovEquivalent b ⟨4,w⟩ ∧ IsKnot ⟨4,w⟩ ∧
      jonesCoefficient ⟨4,w⟩ = oneCoefficient ∧ w.length = 10 ∧
      (∀ i : Fin 4, (w.map Crossing.index).count i ≥ 2) ∧
      ∀ split : Nat, 0 < split ∧ split < 4 → ¬ SeparatedAt split w) ∨
    ∃ v ∈ sixStrandTraceCandidates, IsKnot ⟨5,v⟩ ∧ jonesCoefficient ⟨5,v⟩ = oneCoefficient ∧
      (MarkovEquivalent b ⟨5,v⟩ ∨ MarkovEquivalent b.mirror ⟨5,v⟩) := by
  rcases reduce_six_excess_to_five_or_two_passes b knot unit length with solved | five | six
  · exact .inl solved
  · exact .inr (.inl five)
  obtain ⟨j,s,order,first,last,listed,move,shapeKnot,shapeUnit⟩ := six
  rcases shape_candidate_or_narrow j s order listed first last shapeKnot shapeUnit with
    ⟨small,gaps,size,reduce⟩ | ⟨v,member,equivalent | equivalent⟩
  · rw [signedShape_length j s order first last listed] at size
    have smallKnot := SingletonCut.isKnot_of_markov reduce shapeKnot
    have smallUnit := (jonesCoefficient_markov reduce).symm.trans shapeUnit
    obtain ⟨core,trim,coreKnot,coreUnit,width,len,repeated,unseparated⟩ :=
      representative_without_singletons_or_separation small smallKnot smallUnit (by omega) (by omega)
    have total := move.trans (reduce.trans trim)
    by_cases few : core.gaps ≤ 3
    · exact .inl (total.trans (detectsUnknot_of_word_length_le_nine core coreKnot coreUnit (by omega)))
    by_cases short : core.word.length ≤ core.gaps + 5
    · exact .inl (total.trans (detectsUnknot_of_excess_le_five core coreKnot coreUnit short))
    obtain ⟨c,w⟩ := core
    change c ≤ small.gaps at width
    change ¬ c ≤ 3 at few
    have gaps' : c = 4 := by omega
    subst c
    exact .inr (.inl ⟨w,total,coreKnot,coreUnit,by
      change w.length + small.gaps ≤ small.word.length + 4 at len
      change ¬ w.length ≤ 4 + 5 at short
      omega,repeated,unseparated⟩)
  · have total := move.trans equivalent
    exact .inr (.inr ⟨v,member,SingletonCut.isKnot_of_markov total knot,
      (jonesCoefficient_markov total).symm.trans unit,.inl total⟩)
  · have total := move.mirror.trans equivalent
    exact .inr (.inr ⟨v,member,SingletonCut.isKnot_of_markov total (mirror_knot b knot),
      (jonesCoefficient_markov total).symm.trans (mirror_unit b unit),.inr total⟩)

end Jones
