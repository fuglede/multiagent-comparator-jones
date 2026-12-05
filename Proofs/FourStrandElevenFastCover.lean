import Proofs.FourStrandElevenPackedCover
import Proofs.FourStrandPermutationFast

/-!
Test whether the unsigned lowering recipes execute before evaluating a
signed word's Jones trace. A successful signed replay has the same
target indices as the previously checked positive replay.
-/

namespace Jones.FourStrandEleven

open FourStrandNine (Indices Word signed)
open FourStrandMinimalOrder BraidReduction FourStrandBlockOrder

private theorem indices_rotate {u v : Word}
    (same : u.map Crossing.index = v.map Crossing.index) (cut : Nat) :
    (rotate u cut).map Crossing.index = (rotate v cut).map Crossing.index := by
  simp [rotate, List.map_append, List.map_drop, List.map_take, same]

private theorem lowerTarget_congr {u v p q : Word}
    (source : u.map Crossing.index = v.map Crossing.index)
    (target : p.map Crossing.index = q.map Crossing.index) :
    lowerTarget u p = lowerTarget v q := by
  have sourceLen : u.length = v.length := by simpa using congrArg List.length source
  have targetLen : p.length = q.length := by simpa using congrArg List.length target
  simp only [lowerTarget, sourceLen, targetLen]
  congr 1
  apply congrArg (List.range q.length).any
  funext cut
  have rotated := indices_rotate target cut
  rw [rotated, normalize_indices_congr rotated, source]

private def testPositive : Word → Bool
  | [] => true
  | c :: _ => c.sign == .positive

private def testSeam : Word → Bool
  | [] => true
  | c :: rest => (c :: rest).getLast?.all fun d => d.index != c.index || d.sign == c.sign

private def applicable (w : Word) (edits : List (Edit 3)) : Bool :=
  match edits with
  | [.cycle cut, .braid i j k] => braidSigns (w.drop cut ++ w.take cut) i j k
  | _ => false

private theorem applicable_sound {order : Indices} {w : Word} {edits : List (Edit 3)}
    (same : w.map Crossing.index = order)
    (listed : edits ∈ orderRecipes order) (works : applicable w edits = true) :
    checkTo w (lowerTarget w) edits = true := by
  let positive : Word := order.map fun i => ⟨i,.positive⟩
  have checked : checkTo positive (lowerTarget positive) edits = true :=
    (List.mem_filter.mp listed).2
  have indexed : positive.map Crossing.index = w.map Crossing.index := by
    simp [positive, List.map_map, Function.comp_def, same]
  match edits with
  | [.cycle cut, .braid i j k] =>
    exact checkTo_cycle_braid_of_signs indexed cut i j k
      (fun _ _ h => lowerTarget_congr indexed h) checked works
  | [] | [_] | [.cycle _, .cycle _] | [.cycle _, .exposeCycle _] |
      [.cycle _, .cancel _ _] | [.cycle _, .insert _ _] |
      [.exposeCycle _, _] | [.braid _ _ _, _] | [.cancel _ _, _] | [.insert _ _, _] |
      _ :: _ :: _ :: _ =>
    simp [applicable] at works

private def fastCandidates (order : Indices) : List Word :=
  let recipes := orderRecipes order
  (signed order).filter fun w =>
    testPositive w && testSeam w &&
      !(w.map Crossing.index == order && recipes.any (applicable w)) &&
      TL₄.unitAtTwo w

private theorem mem_fast {order : Indices} {w : Word} (candidate : w ∈ candidatesFor order) :
    w ∈ fastCandidates order := by
  obtain ⟨signing, passes⟩ := List.mem_filter.mp candidate
  change (testPositive w && testSeam w && TL₄.unitAtTwo w &&
    (orderRecipes order).all (fun edits => !(checkTo w (lowerTarget w) edits))) = true at passes
  simp only [Bool.and_eq_true] at passes
  obtain ⟨⟨⟨positive, seam⟩, trace⟩, notLower⟩ := passes
  refine List.mem_filter.mpr ⟨signing, ?_⟩
  have noReject : (w.map Crossing.index == order && (orderRecipes order).any (applicable w)) = false := by
    apply Bool.eq_false_iff.mpr
    intro rejected
    obtain ⟨same, any⟩ := Bool.and_eq_true_iff.mp rejected
    obtain ⟨edits, listed, works⟩ := List.any_eq_true.mp any
    have impossible := List.all_eq_true.mp notLower edits listed
    change (!checkTo w (lowerTarget w) edits) = true at impossible
    simp [applicable_sound (beq_iff_eq.mp same) listed works] at impossible
  simp [positive, seam, trace, noReject]

def fastCoveredRoot (order : Indices) : Bool := (fastCandidates order).all covered

theorem coveredRoot_of_fast {order : Indices} (checked : fastCoveredRoot order = true) :
    coveredRoot order = true :=
  List.all_eq_true.mpr fun w h => List.all_eq_true.mp checked w (mem_fast h)

theorem covered_of_fast (checked : roots.all fastCoveredRoot = true) :
    roots.all coveredRoot = true :=
  List.all_eq_true.mpr fun order h => coveredRoot_of_fast (List.all_eq_true.mp checked order h)

/-- Orders left after minimization under horizontal reflection. -/
def reflectedRoots : List Indices :=
  (rootsWith ClosurePermutation.fourCycleTest).filter reflectionMinimal

/-- The selected orders with a given initial segment. -/
def reflectedRootsFrom (front : Indices) : List Indices :=
  (rootsFrom ClosurePermutation.fourCycleTest front).filter reflectionMinimal

theorem reflectedCover_of_prefixes
    (checked : ∀ front ∈ rootPrefixes, (reflectedRootsFrom front).all fastCoveredRoot = true) :
    reflectedRoots.all fastCoveredRoot = true := by
  apply List.all_eq_true.mpr
  intro order member
  rw [reflectedRoots, rootsWith_eq_flatMap, List.filter_flatMap] at member
  obtain ⟨front,listed,orderListed⟩ := List.mem_flatMap.mp member
  exact List.all_eq_true.mp (checked front listed) order orderListed

/-- Only the reflection-minimal part of the signed cover needs checking. -/
theorem detects_for_word_length_le_eleven_of_reflected_cover
    (checked : reflectedRoots.all fastCoveredRoot = true)
    (remaining : ∀ w ∈ remainingRepresentatives, IsUnknot ⟨3,w⟩)
    (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rcases reduce_eleven_crossings_to_reflected_candidates b length knot unit with done |
    ⟨w,order,listed,wKnot,wUnit,equiv,reflected⟩
  · exact done
  · have accepted := List.all_eq_true.mp checked (w.map Crossing.index)
      (List.mem_filter.mpr ⟨mem_rootsWith_of_mem_roots _
        ClosurePermutation.fourCycleTest_of_cycleCount_one order,reflected⟩)
    rcases covered_sound w (List.all_eq_true.mp accepted w (mem_fast listed)) with short | orbit
    · exact equiv.mpr (recordedWords_detected w short wKnot wUnit)
    · obtain ⟨v,leader,move⟩ := orbitSources_reduced w orbit
      rcases orbitRepresentative_detected v leader with solved | ⟨q,last,transfer⟩
      · exact equiv.mpr (move.mpr solved)
      · exact equiv.mpr (move.mpr (transfer.mpr (remaining q last)))

end Jones.FourStrandEleven
