import Proofs.FiveStrandSignedPass
import Proofs.BraidOrderSymmetry
import Proofs.BraidMarkovReplayWithCuts
import Proofs.MatchingJonesEvaluation

/-! Six signed ascending passes on five strands, with opposite signs in the final three. -/

namespace Jones.FiveStrandSixPass

open FiveStrandSignedPass (pass pass_indices complement complement_twice)
open BraidOrderSymmetry HorizontalReflection
open BoundaryMatchingTransfer

abbrev Masks := Fin 16 × Fin 16 × Fin 16

def half (m : Masks) : BraidWord 4 := pass m.1 ++ pass m.2.1 ++ pass m.2.2

def opposite (m : Masks) : Masks := (complement m.1, complement m.2.1, complement m.2.2)

def word (m : Masks) : BraidWord 4 := half m ++ half (opposite m)

def braid (m : Masks) : Braid := ⟨4,word m⟩

private theorem pass_mirror (m : Fin 16) : (pass m).map Crossing.mirror = pass (complement m) := by
  revert m
  decide +kernel

theorem word_eq_append_mirror (m : Masks) : word m = half m ++ (half m).map Crossing.mirror := by
  simp only [word, half, opposite, List.map_append, pass_mirror]

def indexOrder : List (Fin 4) := (List.replicate 6 (List.finRange 4)).flatten

@[simp] theorem word_indices (m : Masks) : (word m).map Crossing.index = indexOrder := by
  simp only [word, half, indexOrder, List.map_append, pass_indices, List.append_assoc]
  rfl

theorem isKnot (m : Masks) : IsKnot (braid m) := by
  change componentCount ((word m).map fun c => (c.index,Routing.crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount, word_indices]
  decide +kernel

/-- Moving the first pass to the end preserves the opposite-sign form. -/
def turn (m : Masks) : Masks := (m.2.1,m.2.2,complement m.1)

theorem markov_turn (m : Masks) : MarkovEquivalent (braid m) (braid (turn m)) := by
  simpa only [braid, word, half, opposite, turn, complement_twice, List.append_assoc] using
    MarkovEquivalent.step (MarkovStep.cycle (pass m.1) (pass m.2.1 ++ pass m.2.2 ++
      pass (complement m.1) ++ pass (complement m.2.1) ++ pass (complement m.2.2)))

private def reverseMask (x : Fin 16) : Fin 16 :=
  (#v[0,8,4,12,2,10,6,14,1,9,5,13,3,11,7,15] : Vector (Fin 16) 16).get x

/-- Reverse the word and reflect the strand indices. -/
def reflect (m : Masks) : Masks :=
  (reverseMask (complement m.2.2), reverseMask (complement m.2.1), reverseMask (complement m.1))

private theorem pass_reflect (m : Fin 16) : (pass m).reverse.map reflectCrossing = pass (reverseMask m) := by
  revert m
  decide +kernel

private theorem reverseMask_complement (m : Fin 16) :
    complement (reverseMask (complement m)) = reverseMask m := by
  revert m
  decide +kernel

theorem braid_reflect (m : Masks) : reverseReflect (braid m) = braid (reflect m) := by
  simp only [braid, reverseReflect, word, half, opposite, List.reverse_append, List.map_append,
    pass_reflect, List.append_assoc, reflect, reverseMask_complement]

private def SameInvariants (a b : Masks) : Prop :=
  jonesCoefficient (braid a) = jonesCoefficient (braid b) ∧ (IsUnknot (braid a) ↔ IsUnknot (braid b))

private theorem SameInvariants.trans {a b c : Masks} (first : SameInvariants a b)
    (second : SameInvariants b c) : SameInvariants a c :=
  ⟨first.1.trans second.1, first.2.trans second.2⟩

private theorem invariants_turn (m : Masks) : SameInvariants (turn m) m := by
  have move := markov_turn m
  exact ⟨(jonesCoefficient_markov move).symm, ⟨move.trans, move.symm.trans⟩⟩

private theorem invariants_reflect (m : Masks) : SameInvariants (reflect m) m := by
  unfold SameInvariants
  rw [← braid_reflect]
  refine ⟨?_, isUnknot_reverseReflect_iff (braid m)⟩
  change jonesCoefficient ⟨4,(word m).reverse.map reflectCrossing⟩ = _
  rw [jonesCoefficient_reflect]
  exact jonesCoefficient_reverseWord (braid m)

private def rotations : Nat → Masks → List Masks
  | 0, _ => []
  | n+1, m => m :: rotations n (turn m)

def orbit (m : Masks) : List Masks := rotations 6 m ++ rotations 6 (reflect m)

private theorem invariants_of_rotation {a b : Masks} {n : Nat} (member : b ∈ rotations n a) :
    SameInvariants b a := by
  induction n generalizing a with
  | zero => simp [rotations] at member
  | succ n ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨rfl, Iff.rfl⟩
    · exact (ih rest).trans (invariants_turn a)

theorem invariants_of_orbit {a b : Masks} (member : b ∈ orbit a) :
    jonesCoefficient (braid b) = jonesCoefficient (braid a) ∧ (IsUnknot (braid b) ↔ IsUnknot (braid a)) := by
  rcases List.mem_append.mp member with rotated | reflected
  · exact invariants_of_rotation rotated
  · exact (invariants_of_rotation reflected).trans (invariants_reflect a)

/-- Every unit Jones polynomial passes the matching test. -/
theorem unitAtTwo_of_unit (m : Masks) (unit : jonesCoefficient (braid m) = oneCoefficient) :
    unitAtTwo Strands5.model (word m) = true := by
  exact BoundaryMatchingTransfer.unitAtTwo_of_unit Strands5.model Strands5.vertical Strands5.closes_le
    Strands5.loops_le_one (word m) unit

def atUnknot (b : Braid) : Bool := b.gaps == 0 && b.word.isEmpty

private theorem eq_unknot_of_atUnknot {b : Braid} (done : atUnknot b = true) : b = unknot := by
  obtain ⟨n,w⟩ := b
  obtain ⟨width,empty⟩ := Bool.and_eq_true_iff.mp done
  have zero : n = 0 := beq_iff_eq.mp width
  subst n
  have nil : w = [] := List.isEmpty_iff.mp empty
  subst w
  rfl

theorem isUnknot_of_replay {m : Masks} {edits : List BraidMarkovReplayWithCuts.Edit}
    (checked : BraidMarkovReplayWithCuts.checkTo (braid m) atUnknot edits = true) : IsUnknot (braid m) := by
  obtain ⟨target,move,goal⟩ := BraidMarkovReplayWithCuts.checkTo_sound checked
  rw [eq_unknot_of_atUnknot goal] at move
  exact move

end Jones.FiveStrandSixPass
