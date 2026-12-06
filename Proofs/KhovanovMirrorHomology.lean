import Proofs.KhovanovMirrorOrdinary
import Proofs.KhovanovPackedRankCertificate
import Proofs.KhovanovRankFiveWidthFourTables

/-! Ordinary reduced homology in one bidegree gives a dual witness in
the opposite bidegree of the mirror. -/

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

theorem ordinaryMirror_bidegree_mem (b : Braid) (degree : Int × Int) (member : degree ∈ homologyDegrees b) :
    (-degree.1,-degree.2) ∈ homologyDegrees (mirror b) := by
  let C := LinearizedCube.complex b.word
  let D := LinearizedCube.complex (mirrorWord b.word)
  have existsCycle := (findDegreeCycle_correct b degree).mp ((findDegreeCycle_isSome b degree).mpr member)
  obtain ⟨z,support,notBoundary⟩ := existsCycle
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
  apply bidegree_mem_of_cycle (mirror b) _ ⟨dual,closed⟩ dualGrade
  rintro ⟨w,hw⟩
  have vanishesOnBoundary : ordinaryMirrorPair z.val dual = false := by
    change State (mirrorWord b.word) → Bool at w
    change D.d w = dual at hw
    calc
      ordinaryMirrorPair z.val dual = ordinaryMirrorPair z.val (D.d w) := congrArg _ hw.symm
      _ = ordinaryMirrorPair (C.d z.val) w := (ordinaryMirrorPair_differential z.val w).symm
      _ = false := by rw [show C.d z.val = zero from z.property]; exact ordinaryMirrorPair_zeroLeft _
  exact Bool.false_ne_true (vanishesOnBoundary.symm.trans ((read z.val).trans detects))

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

private theorem ordinaryMirror_mem_opposite (b : Braid) (g : Int × Int) :
    g ∈ homologyDegrees (mirror b) ↔ opposite g ∈ homologyDegrees b := by
  have eq := ordinaryMirror_bidegree_mem_iff b (opposite g)
  change opposite (opposite g) ∈ homologyDegrees (mirror b) ↔ opposite g ∈ homologyDegrees b at eq
  rwa [opposite_twice] at eq

private theorem opposite_positive_table :
    (positiveAmbiguousWidthFourTable.map opposite).Perm negativeAmbiguousWidthFourTable := by decide +kernel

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
