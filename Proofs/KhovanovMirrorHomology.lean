import Proofs.KhovanovMirrorOrdinary
import Proofs.KhovanovPackedRankCertificate
import Proofs.KhovanovRankFiveWidthFourTables

/-! The ordinary reduced homology pairs with the homology in the
opposite bidegree of the mirror. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube Pivot Reduction

private def opposite (degree : Int × Int) : Int × Int := (-degree.1,-degree.2)

private theorem ordinaryMirrorPair_zeroLeft {w : BraidWord n} (z : Vector (State (mirrorWord w))) :
    ordinaryMirrorPair zero z = false := by
  simp [ordinaryMirrorPair]

private theorem mirrorPair_detect_right {w : BraidWord n} {z : Vector (State (mirrorWord w))}
    (annihilates : ∀ v, ordinaryMirrorPair v z = false) : z = zero := by
  funext t
  have read := annihilates (basis (ordinaryUnmirrorState t))
  rw [ordinaryMirrorPair, dot_basis _ (states_nodup w) (mem_states _)] at read
  simpa only [zero, Function.comp_apply, ordinaryMirror_unmirror] using read

private theorem exists_ordinaryMirror_dual_cycle (b : Braid) (degree : Int × Int)
    (z : (ofBraid b).differential.Cycle)
    (support : supportedIn State.bidegree degree z.val)
    (notBoundary : ¬ ∃ v, (ofBraid b).differential.d v = z.val) :
    ∃ y : (ofBraid (mirror b)).differential.Cycle,
      supportedIn State.bidegree (opposite degree) y.val ∧ ordinaryMirrorPair z.val y.val = true := by
  let C := (ofBraid b).differential
  let D := (ofBraid (mirror b)).differential
  obtain ⟨evaluate,linear,vanishes,grade,detects⟩ := exists_degree_boundary_evaluation b degree support notBoundary
  let a (s : State b.word) := evaluate (basis s)
  let dual (t : State (mirrorWord b.word)) := a (ordinaryUnmirrorState t)
  have read (v : Vector (State b.word)) : ordinaryMirrorPair v dual = evaluate v := by
    unfold ordinaryMirrorPair dot
    rw [FiniteComplex.evaluate_columns (states b.word) (states_nodup b.word) mem_states evaluate linear]
    apply Linearization.sum_congr
    intro s _
    simp [dual,a]
  have closed : D.d dual = zero := by
    apply mirrorPair_detect_right
    intro v
    exact (ordinaryMirrorPair_differential v dual).symm.trans ((read (C.d v)).trans (vanishes _))
  have dualGrade : supportedIn State.bidegree (opposite degree) dual := by
    intro t outside
    have oppositeDegree := ordinaryMirror_bidegree (ordinaryUnmirrorState t)
    rw [ordinaryMirror_unmirror] at oppositeDegree
    exact grade _ (fun h => outside (oppositeDegree.trans (congrArg opposite h)))
  exact ⟨⟨dual,closed⟩,dualGrade,(read z.val).trans detects⟩

private theorem ordinaryMirrorPair_boundaryLeft (b : Braid) (v : Vector (State b.word))
    (y : (LinearizedCube.complex (mirrorWord b.word)).Cycle) :
    ordinaryMirrorPair ((LinearizedCube.complex b.word).d v) y.val = false := by
  rw [ordinaryMirrorPair_differential, y.property]
  exact dot_zero_right _ _

private theorem ordinaryMirrorPair_boundaryRight (b : Braid) (x : (LinearizedCube.complex b.word).Cycle)
    (v : Vector (State (mirrorWord b.word))) :
    ordinaryMirrorPair x.val ((LinearizedCube.complex (mirrorWord b.word)).d v) = false := by
  rw [← ordinaryMirrorPair_differential, x.property]
  exact ordinaryMirrorPair_zeroLeft _

private theorem eq_of_xor_false {x y : Bool} (h : (x ^^ y) = false) : x = y := by
  cases x <;> cases y <;> simp_all

theorem ordinaryMirror_bidegree_mem (b : Braid) (degree : Int × Int) (member : degree ∈ homologyDegrees b) :
    (-degree.1,-degree.2) ∈ homologyDegrees (mirror b) := by
  obtain ⟨z,support,notBoundary⟩ :=
    (findDegreeCycle_correct b degree).mp ((findDegreeCycle_isSome b degree).mpr member)
  obtain ⟨dual,dualGrade,detects⟩ := exists_ordinaryMirror_dual_cycle b degree z support notBoundary
  apply bidegree_mem_of_cycle (mirror b) _ dual dualGrade
  rintro ⟨w,hw⟩
  have vanishes := ordinaryMirrorPair_boundaryRight b z w
  exact Bool.false_ne_true (vanishes.symm.trans
    ((congrArg (ordinaryMirrorPair z.val) hw).trans detects))

/-- The ordinary chain pairing on homology classes. -/
def ordinaryMirrorHomologyPair (b : Braid) (x : (ofBraid b).differential.Homology)
    (y : (ofBraid (mirror b)).differential.Homology) : Bool :=
  Quotient.liftOn₂ x y (fun u v => ordinaryMirrorPair u.val v.val) (by
    rintro u v u' v' ⟨a,ha⟩ ⟨w,hw⟩
    change (ofBraid b).differential.d a = add u.val u'.val at ha
    change (ofBraid (mirror b)).differential.d w = add v.val v'.val at hw
    calc
      ordinaryMirrorPair u.val v.val = ordinaryMirrorPair u'.val v.val := by
        apply eq_of_xor_false
        exact (dot_add_left (states b.word) u.val u'.val (v.val ∘ ordinaryMirrorState)).symm.trans
          ((congrArg (fun t => ordinaryMirrorPair t v.val) ha).symm.trans
            (ordinaryMirrorPair_boundaryLeft b a v))
      _ = ordinaryMirrorPair u'.val v'.val := by
        apply eq_of_xor_false
        exact (dot_add_right (states b.word) u'.val (v.val ∘ ordinaryMirrorState)
          (v'.val ∘ ordinaryMirrorState)).symm.trans
          ((congrArg (ordinaryMirrorPair u'.val) hw).symm.trans (ordinaryMirrorPair_boundaryRight b u' w)))

theorem ordinaryMirrorHomologyPair_add_left (b : Braid)
    (x x' : (ofBraid b).differential.Homology) (y : (ofBraid (mirror b)).differential.Homology) :
    ordinaryMirrorHomologyPair b ((ofBraid b).differential.addClasses x x') y =
      (ordinaryMirrorHomologyPair b x y ^^ ordinaryMirrorHomologyPair b x' y) := by
  refine Quotient.inductionOn₂ x x' (fun u u' => Quotient.inductionOn y (fun v => ?_))
  exact dot_add_left _ u.val u'.val _

theorem ordinaryMirrorHomologyPair_add_right (b : Braid)
    (x : (ofBraid b).differential.Homology) (y y' : (ofBraid (mirror b)).differential.Homology) :
    ordinaryMirrorHomologyPair b x ((ofBraid (mirror b)).differential.addClasses y y') =
      (ordinaryMirrorHomologyPair b x y ^^ ordinaryMirrorHomologyPair b x y') := by
  refine Quotient.inductionOn₂ y y' (fun v v' => Quotient.inductionOn x (fun u => ?_))
  exact dot_add_right _ u.val (v.val ∘ ordinaryMirrorState) (v'.val ∘ ordinaryMirrorState)

/-- A nonzero homogeneous ordinary class pairs nontrivially with a mirror
class of opposite bidegree. -/
theorem ordinaryMirrorHomologyPair_detect (b : Braid) (q : Int × Int)
    {x : (ofBraid b).differential.Homology} (graded : (ofBraid b).hasDegree q x)
    (nonzero : x ≠ (ofBraid b).differential.zeroClass) :
    ∃ y, (ofBraid (mirror b)).hasDegree (-q.1,-q.2) y ∧ ordinaryMirrorHomologyPair b x y = true := by
  obtain ⟨z,rfl,support⟩ := graded
  have notBoundary : ¬ ∃ v, (ofBraid b).differential.d v = z.val := by
    rintro ⟨v,hv⟩
    apply nonzero
    apply Quotient.sound
    exact ⟨v, by simpa only [add_zero] using hv⟩
  obtain ⟨y,dualGrade,pair⟩ := exists_ordinaryMirror_dual_cycle b q z support notBoundary
  exact ⟨Quotient.mk _ y,⟨y,rfl,dualGrade⟩,pair⟩

@[simp] theorem mirror_twice (b : Braid) : mirror (mirror b) = b := by
  rcases b with ⟨n,w⟩
  simp only [mirror,mirrorWord]
  congr 1
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    cases c with
    | mk i sign => cases sign <;> rfl

/-- Reflection preserves the ordinary bidegree support of the homology. -/
theorem ordinaryMirror_bidegree_mem_iff (b : Braid) (degree : Int × Int) :
    (-degree.1,-degree.2) ∈ homologyDegrees (mirror b) ↔ degree ∈ homologyDegrees b := by
  constructor
  · intro hm
    simpa only [Int.neg_neg, mirror_twice] using
      ordinaryMirror_bidegree_mem (mirror b) (-degree.1,-degree.2) hm
  · exact ordinaryMirror_bidegree_mem b degree

private theorem opposite_twice (g : Int × Int) : opposite (opposite g) = g := by
  cases g
  simp [opposite]

private def nodesAt (c : FiniteComplex) (q : Int × Int) : List c.Index :=
  c.nodes.filter (fun a => c.degree a == q)

private theorem mem_nodesAt (c : FiniteComplex) (q : Int × Int) (a : c.Index) :
    a ∈ nodesAt c q ↔ c.degree a = q := by
  simp [nodesAt,c.complete a]

private def writeBits (c : FiniteComplex) (q : Int × Int)
    (bits : Fin (nodesAt c q).length → Bool) : Vector c.Index := fun a =>
  if has : a ∈ nodesAt c q then bits ⟨(nodesAt c q).idxOf a,List.idxOf_lt_length_of_mem has⟩
  else false

private theorem writeBits_supported (c : FiniteComplex) (q : Int × Int)
    (bits : Fin (nodesAt c q).length → Bool) : supportedIn c.degree q (writeBits c q bits) := by
  intro a outside
  have absent : a ∉ nodesAt c q := fun present => outside ((mem_nodesAt c q a).mp present)
  simp [writeBits,absent]

private theorem writeBits_injective (c : FiniteComplex) (q : Int × Int) :
    Function.Injective (writeBits c q) := by
  intro x y same
  funext i
  have read (bits : Fin (nodesAt c q).length → Bool) : writeBits c q bits (nodesAt c q)[i.val] = bits i := by
    have member : (nodesAt c q)[i.val] ∈ nodesAt c q := List.getElem_mem i.isLt
    have nodup : (nodesAt c q).Nodup := c.nodup.filter _
    have idx := nodup.idxOf_getElem i.val i.isLt
    unfold writeBits
    rw [dite_eq_left member]
    exact congrArg bits (Fin.ext idx)
  exact (read x).symm.trans ((congrFun same _).trans (read y))

private theorem bitVectors_length (n : Nat) : (BraidCubeStates.bitVectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have size (xs : List (Fin n → Bool)) :
        (xs.flatMap fun tail => ([Fin.cases false tail,Fin.cases true tail] : List (Fin (n+1) → Bool))).length =
          2 * xs.length := by
      induction xs with
      | nil => rfl
      | cons x tail h => simp [h] <;> omega
    rw [BraidCubeStates.bitVectors,size,ih,Nat.pow_succ,Nat.mul_comm]

private theorem bitVectorCount_le {m n : Nat} (f : (Fin m → Bool) → (Fin n → Bool))
    (injective : Function.Injective f) : m ≤ n := by
  classical
  have nd : ((BraidCubeStates.bitVectors m).map f).Nodup := by
    apply List.pairwise_map.mpr
    refine (BraidCubeStates.bitVectors_nodup m).imp ?_
    intro x y distinct equal
    exact distinct (injective equal)
  have size := nd.length_le_of_subset (fun v _ => BraidCubeStates.mem_bitVectors n v)
  rw [List.length_map,bitVectors_length,bitVectors_length] at size
  exact Nat.le_of_not_gt (fun less => Nat.not_lt_of_ge size (Nat.pow_lt_pow_right (by decide) less))

private theorem ordinaryMirror_nodesAt_le (b : Braid) (q : Int × Int) :
    (nodesAt (braidNormalForm b).terminal q).length ≤
      (nodesAt (braidNormalForm (mirror b)).terminal (opposite q)).length := by
  let r := braidNormalForm b
  let rd := braidNormalForm (mirror b)
  let cols := nodesAt rd.terminal (opposite q)
  let coordinates := writeBits r.terminal q
  let f (bits : Fin (nodesAt r.terminal q).length → Bool) (i : Fin cols.length) :=
    ordinaryMirrorHomologyPair b (r.classOfCoordinates (coordinates bits))
      (rd.classOfCoordinates (basis cols[i.val]))
  apply bitVectorCount_le f
  intro x y same
  let diff := r.classOfCoordinates (add (coordinates x) (coordinates y))
  have graded : (ofBraid b).hasDegree q diff := by
    apply r.homologyCoordinates_degree.mp
    change supportedIn r.terminal.degree q
      (r.homologyCoordinates (r.classOfCoordinates (add (coordinates x) (coordinates y))))
    rw [r.homologyCoordinates_classOfCoordinates]
    exact (writeBits_supported _ _ _).add (writeBits_supported _ _ _)
  let evaluate (v : Vector rd.terminal.Index) := ordinaryMirrorHomologyPair b diff (rd.classOfCoordinates v)
  have linear (u v : Vector rd.terminal.Index) : evaluate (add u v) = (evaluate u ^^ evaluate v) := by
    unfold evaluate
    rw [rd.classOfCoordinates_add, ordinaryMirrorHomologyPair_add_right]
  have vanishes (h : (ofBraid (mirror b)).differential.Homology)
      (grade : (ofBraid (mirror b)).hasDegree (opposite q) h) : ordinaryMirrorHomologyPair b diff h = false := by
    have support := rd.homologyCoordinates_degree.mpr grade
    calc
      ordinaryMirrorHomologyPair b diff h = evaluate (rd.homologyCoordinates h) :=
        (congrArg (ordinaryMirrorHomologyPair b diff) (rd.classOfCoordinates_homologyCoordinates h)).symm
      _ = Linearization.sum rd.terminal.nodes
          (fun t => rd.homologyCoordinates h t && evaluate (basis t)) :=
        FiniteComplex.evaluate_columns _ rd.terminal.nodup rd.terminal.complete evaluate linear _
      _ = false := by
        refine (Linearization.sum_congr (fun t _ => ?_)).trans (Linearization.sum_false _)
        by_cases inside : rd.terminal.degree t = opposite q
        · have mem : t ∈ cols := (mem_nodesAt _ _ _).mpr inside
          obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
          have output := congrFun same (⟨i,hi⟩ : Fin cols.length)
          have pair : evaluate (basis t) = false := by
            rw [← eq]
            change ordinaryMirrorHomologyPair b (r.classOfCoordinates (add (coordinates x) (coordinates y)))
              (rd.classOfCoordinates (basis cols[i])) = false
            rw [r.classOfCoordinates_add, ordinaryMirrorHomologyPair_add_left]
            change (f x ⟨i,hi⟩ ^^ f y ⟨i,hi⟩) = false
            rw [output,Bool.xor_self]
          rw [pair,Bool.and_false]
        · rw [support t inside,Bool.false_and]
  have trivial : diff = (ofBraid b).differential.zeroClass := by
    apply Classical.byContradiction
    intro nonzero
    obtain ⟨h,grade,pair⟩ := ordinaryMirrorHomologyPair_detect b q graded nonzero
    exact Bool.false_ne_true ((vanishes h grade).symm.trans pair)
  have sumZero : add (coordinates x) (coordinates y) = zero := by
    calc
      add (coordinates x) (coordinates y) = r.homologyCoordinates diff :=
        (r.homologyCoordinates_classOfCoordinates _).symm
      _ = r.homologyCoordinates (ofBraid b).differential.zeroClass := congrArg r.homologyCoordinates trivial
      _ = zero := r.zeroClass_coordinates
  apply writeBits_injective r.terminal q
  funext t
  exact eq_of_xor_false (congrFun sumZero t)

/-- Reflection preserves the ordinary multiplicity in each bidegree. -/
theorem ordinaryMirror_bidegree_count (b : Braid) (q : Int × Int) :
    (homologyDegrees (mirror b)).count (-q.1,-q.2) = (homologyDegrees b).count q := by
  have back := ordinaryMirror_nodesAt_le (mirror b) (opposite q)
  rw [mirror_twice,opposite_twice] at back
  have counts := Nat.le_antisymm back (ordinaryMirror_nodesAt_le b q)
  simp only [homologyDegrees,FiniteComplex.degreeTable,List.count_eq_countP,List.countP_map]
  simpa [nodesAt,List.countP_eq_length_filter,Function.comp_def,opposite] using counts

/-- The mirror homology degree table is the reflected table, including multiplicities. -/
theorem ordinaryMirror_homologyDegrees_perm (b : Braid) :
    ((homologyDegrees b).map (fun q => (-q.1,-q.2))).Perm (homologyDegrees (mirror b)) := by
  apply List.perm_iff_count.mpr
  intro q
  have counts := ordinaryMirror_bidegree_count b (opposite q)
  change (homologyDegrees (mirror b)).count (opposite (opposite q)) =
    (homologyDegrees b).count (opposite q) at counts
  change ((homologyDegrees b).map opposite).count q = _
  rw [opposite_twice] at counts
  rw [counts]
  simp only [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro g _
  simp only [Function.comp_apply,beq_iff_eq]
  constructor
  · intro eq
    simpa only [opposite_twice] using congrArg opposite eq
  · intro eq
    simpa only [opposite_twice] using congrArg opposite eq

private theorem ordinaryMirror_mem_opposite (b : Braid) (g : Int × Int) :
    g ∈ homologyDegrees (mirror b) ↔ opposite g ∈ homologyDegrees b := by
  have eq := ordinaryMirror_bidegree_mem_iff b (opposite g)
  change opposite (opposite g) ∈ homologyDegrees (mirror b) ↔ opposite g ∈ homologyDegrees b at eq
  rwa [opposite_twice] at eq

private theorem opposite_positive_table :
    (positiveAmbiguousWidthFourTable.map opposite).Perm negativeAmbiguousWidthFourTable := by decide +kernel

private theorem opposite_negative_table :
    (negativeAmbiguousWidthFourTable.map opposite).Perm positiveAmbiguousWidthFourTable := by decide +kernel

/-- The two exceptional width-four degree tables are exchanged by the mirror. -/
theorem ordinaryMirror_width_four_table (b : Braid) :
    (homologyDegrees b).Perm positiveAmbiguousWidthFourTable ↔
      (homologyDegrees (mirror b)).Perm negativeAmbiguousWidthFourTable := by
  constructor
  · intro original
    exact ((ordinaryMirror_homologyDegrees_perm b).symm.trans
      (original.map opposite)).trans opposite_positive_table
  · intro mirrored
    have reflected := (ordinaryMirror_homologyDegrees_perm (mirror b)).symm
    rw [mirror_twice] at reflected
    exact (reflected.trans (mirrored.map opposite)).trans opposite_negative_table

/-- The two exceptional width-four supports are exchanged by the mirror. -/
theorem ordinaryMirror_width_four_support (b : Braid) :
    (∀ g, g ∈ homologyDegrees b ↔ g ∈ positiveAmbiguousWidthFourTable) ↔
      (∀ g, g ∈ homologyDegrees (mirror b) ↔ g ∈ negativeAmbiguousWidthFourTable) := by
  have table (g : Int × Int) : g ∈ negativeAmbiguousWidthFourTable ↔ opposite g ∈ positiveAmbiguousWidthFourTable := by
    rw [← opposite_positive_table.mem_iff]
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      rwa [opposite_twice]
    · intro h
      exact List.mem_map.mpr ⟨opposite g,h,opposite_twice g⟩
  constructor
  · intro original g
    exact (ordinaryMirror_mem_opposite b g).trans ((original (opposite g)).trans (table g).symm)
  · intro mirrored g
    have eq := (ordinaryMirror_bidegree_mem_iff b g).symm.trans
      ((mirrored (opposite g)).trans (table (opposite g)))
    rwa [opposite_twice] at eq

end Jones.Khovanov.MirrorCube
