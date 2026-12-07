import Proofs.FiveStrandBalancedPassDetection
import Proofs.BraidMarkovReplayWithCuts

/-! Symmetries and replay certificates for arbitrary signed four-pass words. -/

namespace Jones.FiveStrandFourPass

open FiveStrandSignedPass (pass pass_indices indexOrder complement)
open BraidOrderSymmetry HorizontalReflection

abbrev Masks := Vector (Fin 16) 4
abbrev Half := Fin 256

/-- Read two consecutive pairs of masks in base sixteen. -/
def ofHalves (first second : Half) : Masks :=
  #v[Fin.ofNat 16 (first.val/16), Fin.ofNat 16 first.val,
     Fin.ofNat 16 (second.val/16), Fin.ofNat 16 second.val]

def word (m : Masks) : BraidWord 4 := pass (m.get 0) ++ pass (m.get 1) ++ pass (m.get 2) ++ pass (m.get 3)

def braid (m : Masks) : Braid := ⟨4,word m⟩

@[simp] theorem word_indices (m : Masks) : (word m).map Crossing.index = indexOrder := by
  simp only [word, FiveStrandSignedPass.indexOrder, List.map_append, pass_indices, List.append_assoc]
  rfl

theorem isKnot (m : Masks) : IsKnot (braid m) := by
  change componentCount ((word m).map fun c => (c.index,Routing.crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount, word_indices]
  decide +kernel

/-- The sign function takes a generator index and a pass index. -/
def positive (m : Masks) (i j : Fin 4) : Bool := (m.get j).val.testBit i.val

theorem word_eq_signedWord (m : Masks) : word m = FiveStrandBalancedPass.signedWord (positive m) := by
  simp only [word, FiveStrandBalancedPass.signedWord, pass, positive, List.append_assoc]
  rfl

def turn (m : Masks) : Masks := #v[m.get 1,m.get 2,m.get 3,m.get 0]

def mirror (m : Masks) : Masks := m.map complement

private def reverseMask (x : Fin 16) : Fin 16 := Fin.ofNat 16
  ((List.range 4).foldl (fun u i => 2*u+(x.val.testBit i).toNat) 0)

def reflect (m : Masks) : Masks :=
  #v[reverseMask (m.get 3),reverseMask (m.get 2),reverseMask (m.get 1),reverseMask (m.get 0)]

theorem markov_turn (m : Masks) : MarkovEquivalent (braid m) (braid (turn m)) := by
  change MarkovEquivalent ⟨4,pass (m.get 0) ++ pass (m.get 1) ++ pass (m.get 2) ++ pass (m.get 3)⟩
    ⟨4,pass (m.get 1) ++ pass (m.get 2) ++ pass (m.get 3) ++ pass (m.get 0)⟩
  simpa only [List.append_assoc] using MarkovEquivalent.step
    (MarkovStep.cycle (pass (m.get 0)) (pass (m.get 1) ++ pass (m.get 2) ++ pass (m.get 3)))

private theorem pass_mirror (m : Fin 16) : (pass m).map Crossing.mirror = pass (complement m) := by
  revert m
  decide +kernel

theorem braid_mirror (m : Masks) : (braid m).mirror = braid (mirror m) := by
  have entry (i : Fin 4) : (mirror m).get i = complement (m.get i) := Vector.getElem_map ..
  simp only [braid, Braid.mirror, word, List.map_append, pass_mirror, entry]

private theorem pass_reflect (m : Fin 16) : (pass m).reverse.map reflectCrossing = pass (reverseMask m) := by
  revert m
  decide +kernel

theorem braid_reflect (m : Masks) : reverseReflect (braid m) = braid (reflect m) := by
  simp only [braid, reverseReflect, word, List.reverse_append, List.map_append, pass_reflect,
    List.append_assoc, reflect]
  rfl

/-- The detection assertion for one signing. -/
def Detects (m : Masks) : Prop := jonesCoefficient (braid m) = oneCoefficient → IsUnknot (braid m)

theorem detects_of_balanced (m : Masks)
    (counts : ∀ i, (List.finRange 4).countP (positive m i) = 2) : Detects m := by
  intro unit
  change jonesCoefficient ⟨4,word m⟩ = oneCoefficient at unit
  change IsUnknot ⟨4,word m⟩
  rw [word_eq_signedWord] at unit ⊢
  exact FiveStrandBalancedPass.detects_of_balanced (positive m) counts unit

private theorem detects_iff_of_symmetry {a b : Masks}
    (polynomials : jonesCoefficient (braid a) = oneCoefficient ↔ jonesCoefficient (braid b) = oneCoefficient)
    (unknots : IsUnknot (braid a) ↔ IsUnknot (braid b)) : Detects a ↔ Detects b :=
  ⟨fun h unit => unknots.mp (h (polynomials.mpr unit)),
   fun h unit => unknots.mpr (h (polynomials.mp unit))⟩

private theorem detects_turn (m : Masks) : Detects (turn m) ↔ Detects m := by
  have move := markov_turn m
  exact detects_iff_of_symmetry (by rw [jonesCoefficient_markov move])
    ⟨move.trans,move.symm.trans⟩

private theorem unit_mirror (b : Braid) (unit : jonesCoefficient b = oneCoefficient) :
    jonesCoefficient b.mirror = oneCoefficient := by
  obtain ⟨n,w⟩ := b
  funext e
  rw [show jonesCoefficient (Braid.mirror ⟨n,w⟩) e = jonesCoefficient ⟨n,w⟩ (-e)
    from ThreeStrand.jonesCoefficient_mirror _ _, unit]
  simp [oneCoefficient]

private theorem detects_mirror (m : Masks) : Detects (mirror m) ↔ Detects m := by
  refine detects_iff_of_symmetry ⟨?_,?_⟩ ?_
  · intro unit
    rw [← braid_mirror] at unit
    simpa only [Braid.mirror_mirror] using unit_mirror (braid m).mirror unit
  · rw [← braid_mirror]
    exact unit_mirror (braid m)
  · rw [← braid_mirror]
    exact isUnknot_mirror_iff (braid m)

private theorem detects_reflect (m : Masks) : Detects (reflect m) ↔ Detects m := by
  refine detects_iff_of_symmetry ?_ ?_
  · rw [← braid_reflect]
    change jonesCoefficient ⟨4,(word m).reverse.map reflectCrossing⟩ = oneCoefficient ↔ _
    rw [jonesCoefficient_reflect]
    change jonesCoefficient (reverseWord (braid m)) = oneCoefficient ↔ _
    rw [jonesCoefficient_reverseWord]
  · rw [← braid_reflect]
    exact isUnknot_reverseReflect_iff (braid m)

private def rotations (m : Masks) : List Masks := [m, turn m, turn (turn m), turn (turn (turn m))]

def orbit (m : Masks) : List Masks :=
  rotations m ++ rotations (mirror m) ++ rotations (reflect m) ++ rotations (mirror (reflect m))

private theorem detects_of_rotation {a b : Masks} (member : b ∈ rotations a) : Detects b ↔ Detects a := by
  simp only [rotations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rfl
  · exact detects_turn a
  · exact (detects_turn (turn a)).trans (detects_turn a)
  · exact (detects_turn (turn (turn a))).trans ((detects_turn (turn a)).trans (detects_turn a))

/-- The finite symmetry orbit preserves the detection assertion. -/
theorem detects_iff_of_orbit {a b : Masks} (member : b ∈ orbit a) : Detects b ↔ Detects a := by
  simp only [orbit,List.mem_append] at member
  rcases member with ((rotated | mirrored) | reflected) | both
  · exact detects_of_rotation rotated
  · exact (detects_of_rotation mirrored).trans (detects_mirror a)
  · exact (detects_of_rotation reflected).trans (detects_reflect a)
  · exact (detects_of_rotation both).trans ((detects_mirror (reflect a)).trans (detects_reflect a))

theorem detects_of_replay {m : Masks} {edits : List BraidMarkovReplayWithCuts.Edit}
    (checked : BraidMarkovReplayWithCuts.checkTo (braid m) BraidMarkovReplayWithCuts.covered edits = true) :
    Detects m :=
  BraidMarkovReplayWithCuts.isUnknot_of_covered_replay checked (isKnot m)

end Jones.FiveStrandFourPass
