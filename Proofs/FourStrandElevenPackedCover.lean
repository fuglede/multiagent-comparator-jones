import Proofs.FourStrandElevenOrbitDetection

/-!
The cover checker looks up a signed word by its base-six code. It
decodes the code once to establish that the lookup covers the input word.
-/

namespace Jones.FourStrandEleven

open FourStrandNine (Word)

private def encode (w : Word) : Nat :=
  w.foldl (fun key c => 6*key + 2*c.index.val + if c.sign == .positive then 0 else 1) 0

def covered (w : Word) : Bool :=
  let code := encode w
  (recordedCodes.contains code || orbitSourceCodes.contains code) &&
    decodeSignedWord 11 code == w

theorem covered_sound (w : Word) (accepted : covered w = true) :
    w ∈ recordedWords ∨ w ∈ orbitSources := by
  simp only [covered, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    beq_iff_eq] at accepted
  rcases accepted with ⟨listed,eq⟩
  rcases listed with h | h
  · exact .inl (eq ▸ decode_mem_recordedWords _ h)
  · exact .inr (eq ▸ decode_mem_orbitSources _ h)

def coveredRoot (order : List (Fin 3)) : Bool := (candidatesFor order).all covered

theorem unresolvedAfterOrbits_eq_nil_of_covered
    (accepted : FourStrandMinimalOrder.roots.all coveredRoot = true) :
    unresolvedAfterOrbits = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w member
  obtain ⟨remain, noOrbit⟩ := List.mem_filter.mp member
  obtain ⟨candidate, noShort⟩ := List.mem_filter.mp remain
  obtain ⟨order,root,listed⟩ := List.mem_flatMap.mp candidate
  have check := List.all_eq_true.mp accepted order root
  have wordCheck := List.all_eq_true.mp check w listed
  rcases covered_sound w wordCheck with short | orbit
  · simp [short] at noShort
  · simp [orbit] at noOrbit

/-- Once every unsigned root passes the packed check, the three
remaining representatives exhaust the undecided cases at eleven crossings. -/
theorem reduce_eleven_crossings_of_packed_cover
    (accepted : FourStrandMinimalOrder.roots.all coveredRoot = true)
    (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ v ∈ remainingRepresentatives, IsUnknot b ↔ IsUnknot ⟨3,v⟩ := by
  rcases reduce_eleven_crossings_to_remaining b length knot unit with done | rep | outside
  · exact .inl done
  · exact .inr rep
  · simp [unresolvedAfterOrbits_eq_nil_of_covered accepted] at outside

end Jones.FourStrandEleven
