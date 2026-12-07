import Proofs.BarNatanReidemeisterThreeMonomial
import Proofs.BarNatanReducedModel
import Proofs.KhovanovAssociatedGraded

/-! Transport the two filtered Reidemeister III contractions from sector
coordinates to the concrete braid cubes. -/

namespace Jones.Khovanov.BarNatanReidemeisterThree

open ConcreteCube SectorState Pivot
open ReidemeisterThreeSmoothing (Side Sector)
open Jones.BarNatan.ReidemeisterThree (Chart Model Cochains Grades)
open BarNatanConjugation (monomialComplex quantumFiltered)

noncomputable section

variable {n : Nat} {i j : Fin n} {w : BraidWord n} (adjacent : i.val + 1 = j.val)

private theorem readMonomial_add (side : Side) (u v : Vector (State (word i j side w))) :
    readMonomial adjacent side (add u v) =
      (readMonomial adjacent side u).add (readMonomial adjacent side v) := rfl

private theorem readMonomial_zero (side : Side) :
    readMonomial (w := w) adjacent side zero = Cochains.zero := rfl

private theorem writeMonomial_add (side : Side) (u v : Coordinates i j side w) :
    writeMonomial adjacent side (u.add v) =
      add (writeMonomial adjacent side u) (writeMonomial adjacent side v) := by
  have read := readMonomial_add adjacent side (writeMonomial adjacent side u) (writeMonomial adjacent side v)
  rw [read_writeMonomial, read_writeMonomial] at read
  simpa only [write_readMonomial] using congrArg (writeMonomial adjacent side) read.symm

private theorem writeMonomial_zero (side : Side) :
    writeMonomial (w := w) adjacent side Cochains.zero = zero :=
  write_readMonomial adjacent side zero

private theorem chart_add {o a b p r O A B P R : Type} (e : Chart o a b p r O A B P R)
    (u v : Cochains o a b p r) : e.map (u.add v) = (e.map u).add (e.map v) := by
  apply Cochains.ext <;> simp [Chart.map, Cochains.add]

private abbrev left := monomialModel i j adjacent .aba w
private abbrev right := rightMonomialModel i j adjacent w
private abbrev swap := swapChart i j adjacent w

private def readRight (v : Vector (State (word i j .bab w))) :=
  (swap (w := w) adjacent).map (readMonomial adjacent .bab v)

private def writeRight (v : Cochains (SectorState i j .aba w .none) (SectorState i j .aba w .middle)
    (SectorState i j .aba w .first) (SectorState i j .aba w .middleLast) (SectorState i j .aba w .firstMiddle)) :
    Vector (State (word i j .bab w)) :=
  writeMonomial adjacent .bab ((swap (w := w) adjacent).reverse.map v)

@[simp] private theorem read_writeRight (v) : readRight adjacent (writeRight (w := w) adjacent v) = v := by
  rw [readRight, writeRight, read_writeMonomial, Chart.map_reverse]

@[simp] private theorem write_readRight (v : Vector (State (word i j .bab w))) :
    writeRight adjacent (readRight adjacent v) = v := by
  rw [writeRight, readRight, Chart.reverse_map, write_readMonomial]

private theorem readRight_chain (v : Vector (State (word i j .bab w))) :
    (right adjacent).d (readRight adjacent v) =
      readRight adjacent ((monomialComplex (word i j .bab w)).d v) := by
  change ((monomialModel i j adjacent .bab w).transport (swap (w := w) adjacent)).d
      ((swap (w := w) adjacent).map (readMonomial adjacent .bab v)) = _
  rw [Model.transport_d, monomialModel_read]
  rfl

private theorem writeRight_chain (v) :
    (monomialComplex (word i j .bab w)).d (writeRight adjacent v) = writeRight adjacent ((right adjacent).d v) := by
  have reads := readRight_chain adjacent (writeRight adjacent v)
  rw [read_writeRight] at reads
  simpa only [write_readRight] using congrArg (writeRight adjacent) reads.symm

private theorem writeLeft_chain (v : Coordinates i j .aba w) :
    (monomialComplex (word i j .aba w)).d (writeMonomial adjacent .aba v) =
      writeMonomial adjacent .aba ((left adjacent).d v) := by
  have reads := monomialModel_read adjacent .aba (writeMonomial adjacent .aba v)
  rw [read_writeMonomial] at reads
  simpa only [write_readMonomial] using congrArg (writeMonomial adjacent .aba) reads.symm

private theorem core_swap_back :
    (left (w := w) adjacent).toCore = (right (w := w) adjacent).toCore.flip := by
  rw [monomialCore_swap]
  rfl

/-- The filtered comparison from the first braid word to the second. -/
def compareForward (v : Vector (State (word i j .aba w))) : Vector (State (word i j .bab w)) :=
  writeRight adjacent ((left adjacent).compare (right adjacent) (readMonomial adjacent .aba v))

/-- The filtered comparison from the second braid word to the first. -/
def compareBackward (v : Vector (State (word i j .bab w))) : Vector (State (word i j .aba w)) :=
  writeMonomial adjacent .aba ((right adjacent).compare (left adjacent) (readRight adjacent v))

/-- The contraction transported from sector coordinates at either braid word. -/
def comparisonHomotopy (side : Side) (v : Vector (State (word i j side w))) :
    Vector (State (word i j side w)) :=
  writeMonomial adjacent side (readMonomial adjacent side v).contraction

theorem compareForward_chain (v : Vector (State (word i j .aba w))) :
    compareForward adjacent ((monomialComplex (word i j .aba w)).d v) =
      (monomialComplex (word i j .bab w)).d (compareForward adjacent v) := by
  rw [compareForward, compareForward, writeRight_chain, ← monomialModel_read, Model.compare_chain
    _ _ (monomialCore_swap adjacent) (monomialModel_square adjacent .aba) (rightMonomialModel_square adjacent)]

theorem compareBackward_chain (v : Vector (State (word i j .bab w))) :
    compareBackward adjacent ((monomialComplex (word i j .bab w)).d v) =
      (monomialComplex (word i j .aba w)).d (compareBackward adjacent v) := by
  rw [compareBackward, compareBackward, writeLeft_chain, ← readRight_chain, Model.compare_chain
    _ _ (core_swap_back adjacent) (rightMonomialModel_square adjacent) (monomialModel_square adjacent .aba)]

theorem compareForward_filtered {q : Int} {v : Vector (State (word i j .aba w))}
    (support : quantumFiltered q v) : quantumFiltered q (compareForward adjacent v) := by
  have source := readMonomial_above adjacent .aba v support
  have target := Model.compare_above (left adjacent) (right adjacent) (sectorGrades i j .aba w)
    (monomialModel_square adjacent .aba) (monomialModel_filtered adjacent .aba)
    (rightMonomialModel_filtered adjacent) source
  apply writeMonomial_filtered adjacent .bab
  apply (swap_above adjacent _ q).mp
  rw [Chart.map_reverse]
  exact target

theorem compareBackward_filtered {q : Int} {v : Vector (State (word i j .bab w))}
    (support : quantumFiltered q v) : quantumFiltered q (compareBackward adjacent v) := by
  have source := (swap_above adjacent _ q).mpr (readMonomial_above adjacent .bab v support)
  apply writeMonomial_filtered adjacent .aba
  exact Model.compare_above (right adjacent) (left adjacent) (sectorGrades i j .aba w).flip
    (rightMonomialModel_square adjacent) (rightMonomialModel_filtered adjacent)
    (monomialModel_filtered adjacent .aba) source

theorem comparisonHomotopy_filtered (side : Side) {q : Int} {v : Vector (State (word i j side w))}
    (support : quantumFiltered q v) : quantumFiltered q (comparisonHomotopy adjacent side v) :=
  writeMonomial_filtered adjacent side _ (Cochains.contraction_above (readMonomial_above adjacent side v support))

theorem compareForward_add (u v : Vector (State (word i j .aba w))) :
    compareForward adjacent (add u v) = add (compareForward adjacent u) (compareForward adjacent v) := by
  rw [compareForward, compareForward, compareForward, readMonomial_add, Model.compare_add]
  rw [writeRight, writeRight, writeRight, chart_add, writeMonomial_add]

theorem compareBackward_add (u v : Vector (State (word i j .bab w))) :
    compareBackward adjacent (add u v) = add (compareBackward adjacent u) (compareBackward adjacent v) := by
  rw [compareBackward, compareBackward, compareBackward, readRight, readRight, readRight,
    readMonomial_add, chart_add, Model.compare_add, writeMonomial_add]

theorem comparisonHomotopy_add (side : Side) (u v : Vector (State (word i j side w))) :
    comparisonHomotopy adjacent side (add u v) =
      add (comparisonHomotopy adjacent side u) (comparisonHomotopy adjacent side v) := by
  rw [comparisonHomotopy, comparisonHomotopy, comparisonHomotopy,
    readMonomial_add, Cochains.contraction_add, writeMonomial_add]

theorem compareForward_zero : compareForward (w := w) adjacent zero = zero := by
  rw [compareForward, readMonomial_zero, Model.compare_zero, writeRight, Chart.map_zero, writeMonomial_zero]

theorem compareBackward_zero : compareBackward (w := w) adjacent zero = zero := by
  rw [compareBackward, readRight, readMonomial_zero, Chart.map_zero, Model.compare_zero, writeMonomial_zero]

theorem comparisonHomotopy_zero (side : Side) : comparisonHomotopy (w := w) adjacent side zero = zero := by
  rw [comparisonHomotopy, readMonomial_zero, Cochains.contraction_zero, writeMonomial_zero]

theorem compareBackward_forward (v : Vector (State (word i j .aba w))) :
    compareBackward adjacent (compareForward adjacent v) =
      add v (add ((monomialComplex (word i j .aba w)).d (comparisonHomotopy adjacent .aba v))
        (comparisonHomotopy adjacent .aba ((monomialComplex (word i j .aba w)).d v))) := by
  rw [compareBackward, compareForward, read_writeRight, Model.compare_inverse _ _ (monomialModel_square adjacent .aba)]
  rw [writeMonomial_add, writeMonomial_add, write_readMonomial, monomialModel_read]
  rw [comparisonHomotopy, ← writeLeft_chain]
  rfl

theorem compareForward_backward (v : Vector (State (word i j .bab w))) :
    compareForward adjacent (compareBackward adjacent v) =
      add v (add ((monomialComplex (word i j .bab w)).d (comparisonHomotopy adjacent .bab v))
        (comparisonHomotopy adjacent .bab ((monomialComplex (word i j .bab w)).d v))) := by
  rw [compareForward, compareBackward, read_writeMonomial, Model.compare_inverse _ _ (rightMonomialModel_square adjacent)]
  have writes_add (u z) :
      writeRight (w := w) adjacent (u.add z) = add (writeRight adjacent u) (writeRight adjacent z) := by
    rw [writeRight, writeRight, writeRight, chart_add, writeMonomial_add]
  have writes_homotopy (u : Vector (State (word i j .bab w))) :
      writeRight adjacent (readRight adjacent u).contraction = comparisonHomotopy adjacent .bab u := by
    change writeMonomial adjacent .bab ((swap (w := w) adjacent).reverse.map
      ((swap (w := w) adjacent).map (readMonomial adjacent .bab u)).contraction) = _
    have commute (z) :
        (swap (w := w) adjacent).reverse.map (Cochains.contraction z) =
          Cochains.contraction ((swap (w := w) adjacent).reverse.map z) := by
      apply Cochains.ext <;> simp [Chart.map, Cochains.contraction, Cochains.zero]
    rw [commute, Chart.reverse_map]
    rfl
  rw [writes_add, writes_add, write_readRight, ← writeRight_chain, readRight_chain, writes_homotopy, writes_homotopy]

private abbrev homological {w : BraidWord n} (s : State w) : Int := s.bidegree.1

private theorem sector_homological {side : Side} {s : Sector} (u : SectorState i j side w s) :
    homological u.val = homologicalDegree w (codeHeight u.suffixBits) + (localHeight s : Int) := by
  have height : u.val.height = codeHeight u.suffixBits + localHeight s := by
    rw [State.height, ← u.rebuild, height_prefix]
  change homologicalDegree (word i j side w) u.val.height = _
  rw [height]
  simp [homologicalDegree, negativeCrossings, word]
  omega

private theorem move_homological {side other : Side} {s t : Sector} (m : OrdinaryMatch side s other t)
    (u : SectorState i j side w s) (shift : Int) (offset : (localHeight t : Int) = localHeight s + shift) :
    homological (move adjacent m u).val = homological u.val + shift := by
  rw [sector_homological, sector_homological, move_suffixBits, offset, Int.add_assoc]

private theorem circle_homological (side : Side) (u : SectorState i j side w .first) (b : Bool) :
    homological (withCircle adjacent side u b).val = homological u.val + 1 := by
  rw [sector_homological, sector_homological, withCircle_suffixBits]
  simp [localHeight]
  omega

private abbrev homologicalGrades (i j : Fin n) (side : Side) (w : BraidWord n) :
    Grades (SectorState i j side w .none) (SectorState i j side w .first)
      (SectorState i j side w .middle) (SectorState i j side w .firstMiddle)
      (SectorState i j side w .middleLast) :=
  ⟨homological ∘ Subtype.val, homological ∘ Subtype.val, homological ∘ Subtype.val,
    homological ∘ Subtype.val, homological ∘ Subtype.val⟩

private theorem readMonomial_homological (side : Side) {h : Int} {v : Vector (State (word i j side w))}
    (support : supportedIn homological h v) :
    (homologicalGrades i j side w).homological h (readMonomial adjacent side v) := by
  refine ⟨fun u => support u.val, fun u => support u.val, fun u => support u.val, ?_,
    fun u => support u.val, ?_, ?_, fun u => support u.val, ?_⟩
  · intro u outside
    apply support
    rwa [move_homological adjacent (firstLastMatch side) u 0 rfl, Int.add_zero]
  · intro u outside
    apply support
    rwa [circle_homological]
  · intro u outside
    apply support
    rwa [circle_homological]
  · intro u outside
    apply support
    rwa [move_homological adjacent (firstAllMatch side) u 2 rfl]

private theorem writeMonomial_homological (side : Side) {h : Int} {v : Coordinates i j side w}
    (support : (homologicalGrades i j side w).homological h v) :
    supportedIn homological h (writeMonomial adjacent side v) := by
  obtain ⟨h0, hf, hm, hl, hp, hx, hc, hr, ht⟩ := support
  have every (s : Sector) (u : SectorState i j side w s) (outside : homological u.val ≠ h) :
      writeMonomialSector adjacent side v s u = false := by
    cases s
    · exact h0 u outside
    · exact hf u outside
    · exact hm u outside
    · have shift := move_homological adjacent (firstLastMatch side).reverse u 0 rfl
      rw [Int.add_zero] at shift
      exact hl _ (fun equal => outside (shift.symm.trans equal))
    · exact hp u outside
    · have shift := circle_homological adjacent side (withoutCircle adjacent side u) (circleLabel side u)
      rw [with_withoutCircle] at shift
      change (if circleLabel side u then _ else _) = _
      split
      · exact hx _ (fun equal => outside (shift.trans equal))
      · exact hc _ (fun equal => outside (shift.trans equal))
    · exact hr u outside
    · have shift := move_homological adjacent (firstAllMatch side) (move adjacent (firstAllMatch side).reverse u) 2 rfl
      rw [move_reverse] at shift
      exact ht _ (fun equal => outside (shift.trans equal))
  intro u outside
  exact every (sectorOf u.bits) ⟨u, rfl⟩ outside

private theorem move_homological_support {side other : Side} {s t : Sector}
    (m : OrdinaryMatch side s other t) (same : localHeight s = localHeight t)
    (v : Vector (SectorState i j side w s)) (h k : Int) :
    supportedIn (fun u : SectorState i j other w t => homological u.val + k) h
      ((moveCoefficients i j adjacent w m).forward.map v) ↔
    supportedIn (fun u : SectorState i j side w s => homological u.val + k) h v := by
  have grade (u : SectorState i j side w s) : homological (move adjacent m u).val = homological u.val := by
    have all := move_homological adjacent m u 0 (by rw [same, Int.add_zero])
    simpa only [Int.add_zero] using all
  constructor
  · intro supported u outside
    have found := supported (move adjacent m u) (fun equal => outside (by simpa only [grade] using equal))
    simpa only [moveCoefficients_forward, Function.comp_apply, move_reverse] using found
  · intro supported u outside
    rw [moveCoefficients_forward]
    apply supported
    intro equal
    have same := grade (move adjacent m.reverse u)
    rw [move_reverse] at same
    exact outside ((congrArg (· + k) same).trans equal)

private theorem move_homological_support_zero {side other : Side} {s t : Sector}
    (m : OrdinaryMatch side s other t) (same : localHeight s = localHeight t)
    (v : Vector (SectorState i j side w s)) (h : Int) :
    supportedIn (homological ∘ Subtype.val) h ((moveCoefficients i j adjacent w m).forward.map v) ↔
      supportedIn (homological ∘ Subtype.val) h v := by
  simpa only [Int.add_zero, Function.comp_def] using move_homological_support adjacent m same v h 0

private theorem swap_homological (v : Coordinates i j .bab w) (h : Int) :
    (homologicalGrades i j .aba w).flip.homological h ((swap adjacent).map v) ↔
      (homologicalGrades i j .bab w).homological h v := by
  simp only [Grades.homological, Grades.flip, homologicalGrades, Chart.map, swap, swapChart]
  refine and_congr (move_homological_support_zero adjacent (side := .bab) (other := .aba)
    (s := .none) (t := .none) ⟨rfl,rfl,rfl⟩ rfl v.origin h) ?_
  refine and_congr (move_homological_support_zero adjacent (side := .bab) (other := .aba)
    (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.first h) ?_
  refine and_congr (move_homological_support_zero adjacent (side := .bab) (other := .aba)
    (s := .middle) (t := .first) ⟨rfl,rfl,rfl⟩ rfl v.middle h) ?_
  refine and_congr (move_homological_support_zero adjacent (side := .bab) (other := .aba)
    (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.last h) ?_
  refine and_congr (move_homological_support_zero adjacent (side := .bab) (other := .aba)
    (s := .firstMiddle) (t := .middleLast) ⟨rfl,rfl,rfl⟩ rfl v.firstMiddle h) ?_
  refine and_congr (move_homological_support adjacent (side := .bab) (other := .aba)
    (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.circleX h 1) ?_
  refine and_congr (move_homological_support adjacent (side := .bab) (other := .aba)
    (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.circleOne h 1) ?_
  refine and_congr (move_homological_support_zero adjacent (side := .bab) (other := .aba)
    (s := .middleLast) (t := .firstMiddle) ⟨rfl,rfl,rfl⟩ rfl v.middleLast h) ?_
  exact move_homological_support adjacent (side := .bab) (other := .aba)
    (s := .first) (t := .middle) ⟨rfl,rfl,rfl⟩ rfl v.top h 2

private theorem left_raises {h : Int} {v : Coordinates i j .aba w}
    (support : (homologicalGrades i j .aba w).homological h v) :
    (homologicalGrades i j .aba w).homological (h + 1) ((left adjacent).d v) := by
  have raised := Reduction.monomial_raises_homological ⟨n, word i j .aba w⟩
    (writeMonomial_homological adjacent .aba support)
  have read := readMonomial_homological adjacent .aba raised
  rwa [← monomialModel_read, read_writeMonomial] at read

private theorem readRight_homological {h : Int} {v : Vector (State (word i j .bab w))}
    (support : supportedIn homological h v) :
    (homologicalGrades i j .aba w).flip.homological h (readRight adjacent v) :=
  (swap_homological adjacent _ h).mpr (readMonomial_homological adjacent .bab support)

private theorem writeRight_homological {h : Int} {v}
    (support : (homologicalGrades i j .aba w).flip.homological h v) :
    supportedIn homological h (writeRight adjacent v) := by
  apply writeMonomial_homological adjacent .bab
  apply (swap_homological adjacent _ h).mp
  rwa [Chart.map_reverse]

private theorem right_raises {h : Int} {v}
    (support : (homologicalGrades i j .aba w).flip.homological h v) :
    (homologicalGrades i j .aba w).flip.homological (h + 1) ((right adjacent).d v) := by
  have raised := Reduction.monomial_raises_homological ⟨n, word i j .bab w⟩
    (writeRight_homological adjacent support)
  have read := readRight_homological adjacent raised
  rwa [← readRight_chain, read_writeRight] at read

theorem compareForward_homological {h : Int} {v : Vector (State (word i j .aba w))}
    (support : supportedIn homological h v) : supportedIn homological h (compareForward adjacent v) :=
  writeRight_homological adjacent (Model.compare_homological (left adjacent) (right adjacent)
    (homologicalGrades i j .aba w) (monomialModel_square adjacent .aba) (left_raises adjacent)
    (right_raises adjacent) (readMonomial_homological adjacent .aba support))

theorem compareBackward_homological {h : Int} {v : Vector (State (word i j .bab w))}
    (support : supportedIn homological h v) : supportedIn homological h (compareBackward adjacent v) :=
  writeMonomial_homological adjacent .aba (Model.compare_homological (right adjacent) (left adjacent)
    (homologicalGrades i j .aba w).flip (rightMonomialModel_square adjacent) (right_raises adjacent)
    (left_raises adjacent) (readRight_homological adjacent support))

theorem comparisonHomotopy_homological (side : Side) {h : Int} {v : Vector (State (word i j side w))}
    (support : supportedIn homological h v) :
    supportedIn homological (h - 1) (comparisonHomotopy adjacent side v) :=
  writeMonomial_homological adjacent side (Cochains.contraction_homological
    (readMonomial_homological adjacent side support))

end

end Jones.Khovanov.BarNatanReidemeisterThree

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot BarNatanReidemeisterThree
open ReidemeisterThreeSmoothing (Side)
open BarNatanConjugation (monomialComplex)

noncomputable section

variable {n : Nat} {i j : Fin n} {w : BraidWord n} (adjacent : i.val + 1 = j.val)

private def braidForward : FilteredMap (ofBraid ⟨n, word i j .aba w⟩) (ofBraid ⟨n, word i j .bab w⟩) where
  map := compareForward adjacent
  zeroMap := compareForward_zero adjacent
  addMap := compareForward_add adjacent
  filtered := compareForward_filtered adjacent
  homological := by
    intro h v support
    rw [Int.add_zero]
    exact compareForward_homological adjacent support

private def braidBackward : FilteredMap (ofBraid ⟨n, word i j .bab w⟩) (ofBraid ⟨n, word i j .aba w⟩) where
  map := compareBackward adjacent
  zeroMap := compareBackward_zero adjacent
  addMap := compareBackward_add adjacent
  filtered := compareBackward_filtered adjacent
  homological := by
    intro h v support
    rw [Int.add_zero]
    exact compareBackward_homological adjacent support

private def braidHomotopy (side : Side) : FilteredMap
    (ofBraid ⟨n, word i j side w⟩) (ofBraid ⟨n, word i j side w⟩) (-1) where
  map := comparisonHomotopy adjacent side
  zeroMap := comparisonHomotopy_zero adjacent side
  addMap := comparisonHomotopy_add adjacent side
  filtered := comparisonHomotopy_filtered adjacent side
  homological := fun support => comparisonHomotopy_homological adjacent side support

private theorem add_cancel (u v z : Vector α) (identity : u = add v z) : z = add u v := by
  rw [identity, add_comm v z, add_assoc, add_self, add_zero]

private theorem braid_left_homotopy (v : Vector (State (word i j .aba w))) :
    add ((monomialComplex (word i j .aba w)).d (comparisonHomotopy adjacent .aba v))
      (comparisonHomotopy adjacent .aba ((monomialComplex (word i j .aba w)).d v)) =
    add (compareBackward adjacent (compareForward adjacent v)) v :=
  add_cancel _ _ _ (compareBackward_forward adjacent v)

private theorem braid_right_homotopy (v : Vector (State (word i j .bab w))) :
    add ((monomialComplex (word i j .bab w)).d (comparisonHomotopy adjacent .bab v))
      (comparisonHomotopy adjacent .bab ((monomialComplex (word i j .bab w)).d v)) =
    add (compareForward adjacent (compareBackward adjacent v)) v :=
  add_cancel _ _ _ (compareForward_backward adjacent v)

include adjacent in
/-- The adjacent positive braid relation preserves the ordinary reduced
Khovanov bidegrees, with their multiplicities, for every common suffix. -/
theorem homologyDegrees_braid_front :
    (homologyDegrees ⟨n, word i j .aba w⟩).Perm (homologyDegrees ⟨n, word i j .bab w⟩) := by
  let equivalence : GradedHomologyEquivalence
      (ofBraid ⟨n, word i j .aba w⟩) (ofBraid ⟨n, word i j .bab w⟩) :=
    .ofFilteredHomotopy (FilteredLift.monomial _) (FilteredLift.monomial _)
      (braidForward (w := w) adjacent) (braidBackward (w := w) adjacent)
      (compareForward_chain (w := w) adjacent) (compareBackward_chain (w := w) adjacent)
      (braidHomotopy (w := w) adjacent .aba) (braidHomotopy (w := w) adjacent .bab)
      (by
        intro v
        simp only [FilteredLift.monomial, braidHomotopy, braidForward, braidBackward]
        exact braid_left_homotopy adjacent v)
      (by
        intro v
        simp only [FilteredLift.monomial, braidHomotopy, braidForward, braidBackward]
        exact braid_right_homotopy adjacent v)
  exact equivalence.degreeTable_perm (braidNormalForm _) (braidNormalForm _)

end

end Jones.Khovanov.Reduction
