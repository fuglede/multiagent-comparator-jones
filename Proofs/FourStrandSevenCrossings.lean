import Proofs.BraidReductionCertificate
import Proofs.BraidMirror
import Proofs.FourStrandJonesTrace
import Proofs.FourStrandSingletonDetection
import Proofs.NearMinimumJonesDetection
import Proofs.ThreeStrandDetection

/-!
# Jones detection through seven crossings on four strands

Singleton generators are handled by structural reductions. The
remaining unsigned seven-letter words are covered by 24 cyclic
representatives. For each sign assignment Lean checks a bounded
Markov reduction or an exact Burau trace obstruction.
-/

namespace Jones.FourStrandSevenCrossings

open CoxeterBraid

private abbrev Word := BraidWord 3
private abbrev Indices := List (Fin 3)

private def indices : Nat → List Indices
  | 0 => [[]]
  | n+1 => (List.finRange 3).flatMap fun i => (indices n).map (i :: ·)

private theorem mem_indices (xs : Indices) : xs ∈ indices xs.length := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons i xs ih =>
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map_of_mem ih⟩

private def signed : Indices → List Word
  | [] => [[]]
  | i::xs => (signed xs).flatMap fun w => [⟨i,.positive⟩ :: w, ⟨i,.negative⟩ :: w]

private theorem mem_signed (w : Word) : w ∈ signed (w.map Crossing.index) := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons c w ih =>
    obtain ⟨i,s⟩ := c
    change ⟨i,s⟩ :: w ∈ (signed (w.map Crossing.index)).flatMap fun tail =>
      [⟨i,.positive⟩ :: tail, ⟨i,.negative⟩ :: tail]
    apply List.mem_flatMap.mpr
    exact ⟨w,ih,by cases s <;> simp⟩

private def rotate (xs : List α) (cut : Nat) : List α := xs.drop cut ++ xs.take cut

private def eligible (xs : Indices) : Bool :=
  (List.finRange 3).all (fun i => 2 ≤ xs.count i) && ClosurePermutation.cycleCount xs == 1

private def roots : List Indices :=
  [[0,0,0,1,2,1,2], [0,0,0,2,1,2,1], [0,0,1,0,2,1,2], [0,0,1,2,0,1,2],
   [0,0,1,2,1,0,2], [0,0,2,0,1,2,1], [0,0,2,1,0,2,1], [0,0,2,1,2,0,1],
   [0,1,0,1,2,1,2], [0,1,0,1,2,2,2], [0,1,0,2,0,1,2], [0,1,0,2,1,0,2],
   [0,1,0,2,1,2,1], [0,1,0,2,1,2,2], [0,1,0,2,2,1,2], [0,1,0,2,2,2,1],
   [0,1,2,0,1,2,1], [0,1,2,0,1,2,2], [0,1,2,0,2,1,2], [0,1,2,0,2,2,1],
   [0,1,2,1,0,2,1], [0,1,2,2,0,2,1], [0,2,1,0,2,1,2], [0,2,1,0,2,2,1]]

private def covered (xs : Indices) : Bool :=
  !eligible xs || (List.range xs.length).any fun cut => roots.contains (rotate xs cut)

set_option maxHeartbeats 1500000 in
private theorem cover_head (i : Fin 3) : (indices 6).all (fun tail => covered (i :: tail)) = true := by
  rcases TL₄.fin_three i with rfl | rfl | rfl <;> decide +kernel

private theorem coverage (xs : Indices) (seven : xs.length = 7) (keep : eligible xs = true) :
    ∃ cut, rotate xs cut ∈ roots := by
  cases xs with
  | nil => simp at seven
  | cons i tail =>
    have ht : tail.length = 6 := by simp at seven; omega
    have found := List.all_eq_true.mp (cover_head i) tail (ht ▸ mem_indices tail)
    simp only [covered,keep,Bool.not_true,Bool.false_or] at found
    obtain ⟨cut,_,hc⟩ := List.any_eq_true.mp found
    exact ⟨cut,List.contains_iff_mem.mp hc⟩

private def tracePass (a : Rat) (w : Word) : Bool :=
  let d := TL₄.loopValue a
  let s : Int := if TL₄.writhe w % 2 = 0 then 1 else -1
  d == (s : Rat) * a ^ (-2 * TL₄.writhe w) *
    ((d^4-3*d^2+1)+(d^2-1)*TL₄.standardBurauTrace (a^(-4 : Int)) (a^(4 : Int)) w +
      TL₄.foldedBurauTrace (a^(-4 : Int)) (a^(4 : Int)) w)

private theorem tracePass_of_unit (w : Word) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    tracePass 2 w = true :=
  beq_iff_eq.mpr (TL₄.unitJones_trace_constraint 2 (by decide) w unit)

private theorem singleton_detection (w : Word) (i : Fin 3)
    (once : (w.map Crossing.index).count i = 1) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases TL₄.fin_three i with rfl | rfl | rfl
  · apply detectsUnknot_of_singletons_outside_interval w 1 2 (by decide) (by decide) _ unit
    intro j outside
    have bound := j.isLt
    have eq : j = 0 := Fin.ext (by omega)
    simpa only [eq] using once
  · exact SingletonCut.detects_for_four_strands_middle_singleton w once knot unit
  · apply detectsUnknot_of_singletons_outside_interval w 0 2 (by decide) (by decide) _ unit
    intro j outside
    have bound := j.isLt
    have eq : j = 2 := Fin.ext (by omega)
    simpa only [eq] using once

private def detectionClass (b : Braid) : Bool :=
  b.gaps ≤ 2 || b.word.length ≤ b.gaps + 2 ||
    (b.gaps == 3 && (List.finRange b.gaps).any (fun i => (b.word.map Crossing.index).count i == 1))

private theorem detects_analytic (b : Braid) (matchClass : detectionClass b = true)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  simp only [detectionClass,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at matchClass
  rcases matchClass with (width | length) | ⟨four,existsCut⟩
  · exact TL₃.detectsUnknot_of_gaps_le_two b width unit
  · exact detectsUnknot_of_length_le_gaps_add_two b knot length unit
  · obtain ⟨n,w⟩ := b
    dsimp at four
    subst n
    obtain ⟨i,_,once⟩ := List.any_eq_true.mp existsCut
    exact singleton_detection w i (beq_iff_eq.mp once) knot unit

private def checkWord (w : Word) : Bool :=
  (BraidReduction.reduceTo detectionClass 1 0 ⟨3,w⟩).isSome || !tracePass 2 w ||
    (BraidReduction.reduceTo detectionClass 8 4 ⟨3,w⟩).isSome

private def firstPositive : Word → Bool
  | [] => true
  | c :: _ => decide (c.sign = .positive)

private def checkRoot (root : Indices) : Bool := ((signed root).filter firstPositive).all checkWord

set_option maxHeartbeats 1000000 in
private theorem all_checked (root : Indices) (member : root ∈ roots) : checkRoot root = true := by
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem detected_after (b : Braid) (fuel edits : Nat)
    (found : (BraidReduction.reduceTo detectionClass fuel edits b).isSome = true)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  cases eq : BraidReduction.reduceTo detectionClass fuel edits b with
  | none => simp [eq] at found
  | some cert =>
    have targetKnot := (isKnot_iff_closureCount _).mpr
      ((closureCount_markov cert.sound).symm.trans ((isKnot_iff_closureCount _).mp knot))
    have targetUnit := (jonesCoefficient_markov cert.sound).symm.trans unit
    exact cert.sound.trans (detects_analytic cert.reached cert.accept targetKnot targetUnit)

private theorem detected_positive_root (w : Word) (member : w.map Crossing.index ∈ roots)
    (positive : firstPositive w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  have passed := List.all_eq_true.mp (all_checked _ member) w (List.mem_filter.mpr ⟨mem_signed w,positive⟩)
  simp only [checkWord,Bool.or_eq_true,Bool.not_eq_true'] at passed
  rcases passed with (easy | rejects) | reduced
  · exact detected_after _ _ _ easy knot unit
  · rw [tracePass_of_unit w unit] at rejects
    contradiction
  · exact detected_after _ _ _ reduced knot unit

private theorem detected_root (w : Word) (member : w.map Crossing.index ∈ roots)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  by_cases positive : firstPositive w = true
  · exact detected_positive_root w member positive knot unit
  let b : Braid := ⟨3,w⟩
  have mirrorPositive : firstPositive b.mirror.word = true := by
    cases w with
    | nil => simp [firstPositive] at positive
    | cons c tail => cases h : c.sign <;> simp_all [b,firstPositive,Braid.mirror,Crossing.mirror,Sign.flip]
  have mirrorMember : b.mirror.word.map Crossing.index ∈ roots := by
    rw [Braid.indices_mirror]
    exact member
  have mirrorKnot : IsKnot b.mirror := by
    rw [isKnot_iff_closureCount,Braid.indices_mirror]
    exact (isKnot_iff_closureCount b).mp knot
  have mirrorUnit : jonesCoefficient b.mirror = oneCoefficient := by
    funext e
    change jonesCoefficient b.mirror e = oneCoefficient e
    rw [show jonesCoefficient b.mirror e = jonesCoefficient b (-e) from
      ThreeStrand.jonesCoefficient_mirror w e]
    simp [b,unit,oneCoefficient]
  exact (isUnknot_mirror_iff b).mp
    (detected_positive_root b.mirror.word mirrorMember mirrorPositive mirrorKnot mirrorUnit)

private theorem count_three (xs : Indices) : xs.count 0 + xs.count 1 + xs.count 2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    rcases TL₄.fin_three i with rfl | rfl | rfl <;> simp <;> omega

/-- Every closed four-strand knot word of length at most seven with unit
Jones coefficients is Markov equivalent to the unknot. -/
theorem detects_for_four_strands_length_le_seven (w : Word) (length : w.length ≤ 7)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  by_cases singleton : ∃ i : Fin 3, (w.map Crossing.index).count i = 1
  · obtain ⟨i,h⟩ := singleton
    exact singleton_detection w i h knot unit
  obtain ⟨_,_,counts⟩ := GeneratorRepetition.extra_indices ⟨3,w⟩ knot
  have repeated (i : Fin 3) : 2 ≤ (w.map Crossing.index).count i := by
    have bound := counts i
    have notOnce : (w.map Crossing.index).count i ≠ 1 := fun h => singleton ⟨i,h⟩
    change (w.map Crossing.index).count i = 1 + _ at bound
    omega
  have total := count_three (w.map Crossing.index)
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at parity
  rw [List.length_map] at total
  have seven : w.length = 7 := by
    have h₀ := repeated 0
    have h₁ := repeated 1
    have h₂ := repeated 2
    omega
  have count := (isKnot_iff_closureCount _).mp knot
  change closureCount (w.map Crossing.index) = 1 at count
  have keep : eligible (w.map Crossing.index) = true := by
    simp only [eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨fun i _ => repeated i,(closureCount_eq_cycleCount _).symm.trans count⟩
  obtain ⟨cut,atRoot⟩ := coverage _ (by simpa using seven) keep
  have rotated : MarkovEquivalent ⟨3,w⟩ ⟨3,rotate w cut⟩ := by
    simpa [rotate,List.take_append_drop] using
      MarkovEquivalent.step (MarkovStep.cycle (w.take cut) (w.drop cut))
  have knotRotated := (isKnot_iff_closureCount _).mpr
    ((closureCount_markov rotated).symm.trans ((isKnot_iff_closureCount _).mp knot))
  have unitRotated := (jonesCoefficient_markov rotated).symm.trans unit
  exact rotated.trans (detected_root _ (by simpa [rotate,List.map_append,List.map_drop,List.map_take] using atRoot)
    knotRotated unitRotated)

end Jones.FourStrandSevenCrossings
