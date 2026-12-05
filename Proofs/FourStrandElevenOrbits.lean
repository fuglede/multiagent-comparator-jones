import Proofs.FourStrandElevenReplay
import Proofs.BraidReversal

/-!
# Symmetry certificates for eleven-crossing words

A table entry relates a word to a representative by reversal, index
reflection, mirroring, and a checked replay of Markov moves.
-/

namespace Jones.FourStrandEleven

open FourStrandNine (Word)
open FourStrandBlockOrder (normalize normalize_equiv)
open BraidOrderSymmetry
open BraidReduction

private def applySymmetry (rev reflect mir : Bool) (w : Word) : Word :=
  let v := if rev then w.reverse else w
  let v := if reflect then v.map HorizontalReflection.reflectCrossing else v
  if mir then v.map Crossing.mirror else v

private theorem isUnknot_applySymmetry_iff (rev reflect mir : Bool) (w : Word) :
    IsUnknot ⟨3,applySymmetry rev reflect mir w⟩ ↔ IsUnknot ⟨3,w⟩ := by
  let b : Braid := ⟨3,w⟩
  let r := reverseWord b
  let f := reflectWord b
  let rf := reflectWord r
  cases rev <;> cases reflect <;> cases mir
  · rfl
  · exact isUnknot_mirror_iff b
  · exact isUnknot_reflectWord_iff b
  · exact (isUnknot_mirror_iff f).trans (isUnknot_reflectWord_iff b)
  · exact isUnknot_reverseWord_iff b
  · exact (isUnknot_mirror_iff r).trans (isUnknot_reverseWord_iff b)
  · exact (isUnknot_reflectWord_iff r).trans (isUnknot_reverseWord_iff b)
  · exact (isUnknot_mirror_iff rf).trans
      ((isUnknot_reflectWord_iff r).trans (isUnknot_reverseWord_iff b))

/-- The three bits specify mirroring, reversal, and index reflection, respectively. -/
private def symmetry (mode : Nat) (w : Word) : Word :=
  applySymmetry (mode / 2 % 2 == 1) (mode / 4 % 2 == 1) (mode % 2 == 1) w

private theorem isUnknot_symmetry_iff (mode : Nat) (w : Word) :
    IsUnknot ⟨3,symmetry mode w⟩ ↔ IsUnknot ⟨3,w⟩ :=
  isUnknot_applySymmetry_iff _ _ _ _

private abbrev OrbitEntry := Nat × Nat × Nat × List (Edit 3)

private def representatives : Array Nat := #[133040584, 133114454, 121077395, 121077485, 133115291, 121078295, 121101503, 133313021, 121800560, 121801343, 133558937, 133563707, 121807943, 133563797, 133675109, 133675163, 121947251, 133704568, 121947791, 122217872, 134253662, 122592902, 134906498, 134859848, 134579948]

private def batches : List (List OrbitEntry) := [
  [
    (133040584, 0, 0, []),
    (121802615, 0, 6, [.cycle 4, .braid 0 0 0, .cycle 6]),
    (133114454, 1, 0, []),
    (121102753, 1, 3, [.cycle 6]),
    (133558982, 1, 5, [.cycle 8, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 3]),
    (121954873, 1, 6, [.cycle 5, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 1]),
    (121077395, 2, 0, []),
    (121077485, 3, 0, []),
    (133145581, 3, 3, [.cycle 6]),
    (121803245, 3, 5, [.cycle 6]),
    (133745629, 3, 6, [.cycle 1]),
    (133115291, 4, 0, []),
    (121109375, 4, 3, [.cycle 6]),
    (133524481, 4, 4, [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 3]),
    (133312931, 4, 6, [.cycle 5, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 7]),
    (121078295, 5, 0, []),
    (133146371, 5, 3, [.cycle 6]),
    (122051300, 5, 5, [.cycle 8]),
    (133675444, 5, 6, [.cycle 10]),
    (121101503, 6, 0, [])
  ],
  [
    (133143584, 6, 3, [.cycle 6]),
    (134899340, 6, 5, [.cycle 9, .braid 0 0 0, .cycle 7]),
    (134975675, 6, 7, [.cycle 10, .braid 0 0 0, .cycle 4]),
    (133313021, 7, 0, []),
    (133499641, 7, 2, [.cycle 7]),
    (121801667, 7, 5, [.cycle 4, .braid 0 0 0, .cycle 2]),
    (133735513, 7, 6, [.cycle 4, .braid 0 0 0, .cycle 8]),
    (121800560, 8, 0, []),
    (133705381, 8, 3, [.cycle 7]),
    (121958113, 8, 5, [.cycle 6, .braid 0 0 0, .cycle 1]),
    (133558802, 8, 6, [.cycle 2, .braid 0 0 0, .cycle 9]),
    (121801343, 9, 0, []),
    (133733569, 9, 3, [.cycle 7]),
    (134899325, 9, 5, [.cycle 9, .braid 0 0 0, .cycle 7]),
    (137313496, 9, 6, [.cycle 10]),
    (135869915, 9, 7, [.cycle 10, .braid 0 0 0, .cycle 4]),
    (133558937, 10, 0, []),
    (121987273, 10, 3, [.cycle 7]),
    (133674326, 10, 5, [.cycle 2, .braid 0 0 0, .cycle 3]),
    (121954760, 10, 6, [.cycle 6, .braid 0 0 0, .cycle 7])
  ],
  [
    (133563707, 11, 0, []),
    (121994543, 11, 3, [.cycle 7]),
    (133499528, 11, 4, [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4]),
    (133353413, 11, 6, [.cycle 6, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 6]),
    (121807943, 12, 0, []),
    (133750307, 12, 3, [.cycle 7]),
    (122047322, 12, 5, [.cycle 8]),
    (133693768, 12, 6, [.cycle 10]),
    (133563797, 13, 0, []),
    (121988063, 13, 3, [.cycle 7]),
    (134754053, 13, 4, [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1]),
    (134753093, 13, 6, [.cycle 6, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 6]),
    (133675109, 14, 0, []),
    (121982828, 14, 3, [.cycle 7]),
    (135933074, 14, 5, [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 9]),
    (135139895, 14, 6, [.cycle 2, .braid 0 0 1, .cycle 8]),
    (133675163, 15, 0, []),
    (121994492, 15, 3, [.cycle 7]),
    (133526258, 15, 4, [.cycle 8]),
    (133348823, 15, 6, [.cycle 10])
  ],
  [
    (121947251, 16, 0, []),
    (133734560, 16, 3, [.cycle 7]),
    (134644517, 16, 5, [.cycle 9, .braid 0 0 0, .cycle 10]),
    (134974997, 16, 7, [.cycle 10, .braid 0 0 0, .cycle 5]),
    (133704568, 17, 0, []),
    (122047232, 17, 3, [.cycle 7]),
    (133750277, 17, 5, [.cycle 8]),
    (121982903, 17, 6, [.cycle 10]),
    (121947791, 18, 0, []),
    (133733480, 18, 3, [.cycle 7]),
    (135017492, 18, 5, [.cycle 9, .braid 0 0 0, .cycle 6]),
    (134975012, 18, 7, [.cycle 10, .braid 0 0 0, .cycle 5]),
    (122217872, 19, 0, []),
    (134258498, 19, 3, [.cycle 6]),
    (134966207, 19, 4, [.cycle 8]),
    (134909882, 19, 6, []),
    (134253662, 20, 0, []),
    (122219708, 20, 3, [.cycle 6]),
    (134256698, 20, 5, [.cycle 5]),
    (122217962, 20, 6, [.cycle 1])
  ],
  [
    (122592902, 21, 0, []),
    (134023928, 21, 3, [.cycle 5]),
    (134023442, 21, 4, []),
    (122593238, 21, 7, [.cycle 5]),
    (134906498, 22, 0, []),
    (134579999, 22, 3, [.cycle 3]),
    (135933209, 22, 4, [.cycle 3, .exposeCycle 1, .braid 0 0 0, .cycle 9]),
    (135878819, 22, 6, [.cycle 4, .braid 0 0 1, .cycle 2]),
    (134859848, 23, 0, []),
    (134626654, 23, 3, [.cycle 3]),
    (125856809, 23, 4, [.cycle 3, .exposeCycle 1, .braid 0 0 0, .cycle 9]),
    (129933782, 23, 4, [.cycle 3, .exposeCycle 1, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 9]),
    (125802419, 23, 6, [.cycle 4, .braid 0 0 1, .cycle 2]),
    (138650648, 23, 7, [.cycle 4, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 9]),
    (134579948, 24, 0, []),
    (134906584, 24, 3, [.cycle 3]),
    (135057587, 24, 4, [.cycle 1, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 2]),
    (135933062, 24, 6, [.cycle 2, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 4])
  ]
]

private def verifiedOrbit (entry : OrbitEntry) : Bool :=
  let (packedSource, leader, mode, edits) := entry
  representatives[leader]?.any fun packedLeader =>
    checkTo (symmetry mode (decodeSignedWord 11 packedLeader))
      (fun v => normalize v == normalize (decodeSignedWord 11 packedSource)) edits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem batches_verifiedOrbit (batch : List OrbitEntry) (listed : batch ∈ batches) :
    batch.all verifiedOrbit = true := by
  simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- All eleven-crossing words explicitly covered by the symmetry certificates. -/
def orbitSources : List Word := batches.flatten.map fun entry => decodeSignedWord 11 entry.1

/-- The base-six codes of the words covered by the symmetry table. -/
def orbitSourceCodes : List Nat := batches.flatten.map Prod.fst

theorem decode_mem_orbitSources (code : Nat) (listed : code ∈ orbitSourceCodes) :
    decodeSignedWord 11 code ∈ orbitSources := by
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp listed
  exact List.mem_map_of_mem member

/-- The possible representatives for words in the symmetry table. -/
def orbitRepresentatives : List Word := representatives.toList.map (decodeSignedWord 11)

theorem orbitSources_length : orbitSources.length = 98 := by decide +kernel

theorem orbitRepresentatives_length : orbitRepresentatives.length = 25 := by decide +kernel

theorem orbitSources_reduced (w : Word) (listed : w ∈ orbitSources) :
    ∃ leader ∈ orbitRepresentatives, IsUnknot ⟨3,w⟩ ↔ IsUnknot ⟨3,leader⟩ := by
  obtain ⟨⟨source,leader,mode,edits⟩,member,equal⟩ := List.mem_map.mp listed
  change decodeSignedWord 11 source = w at equal
  obtain ⟨batch,known,entry⟩ := List.mem_flatten.mp member
  have good := List.all_eq_true.mp (batches_verifiedOrbit batch known) _ entry
  cases h : representatives[leader]? with
  | none => simp [verifiedOrbit,h] at good
  | some packed =>
    have accepted : checkTo (symmetry mode (decodeSignedWord 11 packed))
        (fun v => normalize v == normalize w) edits = true := by
      simpa [verifiedOrbit,h,equal] using good
    obtain ⟨v,replay,goal⟩ := checkTo_sound accepted
    have same : normalize v = normalize w := beq_iff_eq.mp goal
    have move : MarkovEquivalent ⟨3,symmetry mode (decodeSignedWord 11 packed)⟩ ⟨3,w⟩ := by
      refine replay.trans ((normalize_equiv v).markov.trans ?_)
      rw [same]
      exact (normalize_equiv w).markov.symm
    refine ⟨decodeSignedWord 11 packed, List.mem_map.mpr ⟨packed, ?_, rfl⟩, ?_⟩
    · exact List.mem_of_getElem? (by simpa using h)
    · exact ⟨fun unknot => (isUnknot_symmetry_iff mode _).mp (move.trans unknot),
        fun unknot => move.symm.trans ((isUnknot_symmetry_iff mode _).mpr unknot)⟩

/-- The outstanding part of the computed cover outside the checked orbit table. -/
def unresolvedAfterOrbits : List Word := unresolved.filter (!orbitSources.contains ·)

theorem reduce_eleven_crossings_to_orbits (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      (∃ v ∈ orbitRepresentatives, IsUnknot b ↔ IsUnknot ⟨3,v⟩) ∨
      ∃ v ∈ unresolvedAfterOrbits, IsKnot ⟨3,v⟩ ∧
        jonesCoefficient ⟨3,v⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨3,v⟩) := by
  rcases reduce_eleven_crossings_to_unresolved b length knot unit with done |
    ⟨v,listed,vKnot,vUnit,equiv⟩
  · exact .inl done
  by_cases known : v ∈ orbitSources
  · obtain ⟨leader,member,reduced⟩ := orbitSources_reduced v known
    exact .inr (.inl ⟨leader,member,equiv.trans reduced⟩)
  · have member : v ∈ unresolvedAfterOrbits :=
      List.mem_filter.mpr ⟨listed,by simpa using known⟩
    exact .inr (.inr ⟨v,member,vKnot,vUnit,equiv⟩)

end Jones.FourStrandEleven
