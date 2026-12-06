import Proofs.FourStrandElevenDetection

/-! Compact encodings for twelve-crossing Markov replays. -/
namespace Jones.FiveStrandTwelve

abbrev ReplayRecipe := Nat × List Nat

private def decodeWord : Nat → Nat → BraidWord 4
  | 0, _ => []
  | fuel+1, code =>
    let digit := code % 9
    ⟨Fin.ofNat 4 ((digit-1)/2), if digit % 2 == 1 then .positive else .negative⟩ ::
      decodeWord fuel (code/9)

private def digit (code index : Nat) : Nat := code / 16 ^ index % 16

private def decodeArtin (n code : Nat) : BraidReduction.Edit n :=
  match digit code 0 with
  | 1 => .cycle (digit code 1)
  | 2 => .braid (digit code 1) (digit code 2) (digit code 3)
  | 3 => .cancel (digit code 1) (digit code 2)
  | 5 => .exposeCycle (digit code 1)
  | _ =>
    if valid : digit code 1 < n then
      .insert ⟨digit code 1,valid⟩ (if digit code 2 == 1 then .positive else .negative)
    else .cycle 0

private def decodeFixed (n : Nat) : Nat → Nat → List (BraidReduction.Edit n)
  | 0, _ => []
  | fuel+1, code => if code == 0 then [] else
      decodeArtin n (code % 65536) :: decodeFixed n fuel (code / 65536)

private def decodeMove (code : Nat) : BraidMarkovReplay.Edit :=
  match digit code 0 with
  | 7 => .flype (digit code 1) (digit code 2) (digit code 3) (digit code 4 == 1)
  | 8 => .trim (digit code 1) (digit code 2 == 1)
  | 9 => .stabilize (digit code 1) (digit code 2 == 1)
      (if digit code 3 == 1 then .positive else .negative)
  | n => .fixed n (decodeFixed n 32 (code/16))

private def covered (b : Braid) : Bool :=
  decide (b.word.length ≤ 11) || decide (b.gaps ≤ 2) || decide (b.word.length ≤ b.gaps+6) ||
    (b.word.length == 12 && (List.finRange b.gaps).any fun i => (b.word.map Crossing.index).count i == 1)

private theorem covered_detects {b : Braid} (pass : covered b = true) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  rcases pass with ((short | narrow) | limited) | ⟨length, single⟩
  · exact FourStrandEleven.detects_for_word_length_le_eleven b short knot unit
  · exact TL₃.detectsUnknot_of_gaps_le_two b narrow unit
  · exact detectsUnknot_of_excess_le_six b knot unit limited
  · obtain ⟨i, _, once⟩ := List.any_eq_true.mp single
    obtain ⟨small, _, shorter, move⟩ := SingletonCut.collapse_singleton_at b i (beq_iff_eq.mp once)
    exact move.trans (FourStrandEleven.detects_for_word_length_le_eleven small (by omega)
      (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

/-- The signed twelve-crossing braid in a packed replay. -/
def replayWord (p : ReplayRecipe) : BraidWord 4 := decodeWord 12 p.1

/-- Check the packed Artin and Markov steps against an existing detection class. -/
def checkReplayRecipe (p : ReplayRecipe) : Bool :=
  BraidMarkovReplay.checkTo ⟨4,replayWord p⟩ covered (p.2.map decodeMove)


theorem isUnknot_of_checkReplayRecipe {p : ReplayRecipe}
    (checked : checkReplayRecipe p = true)
    (knot : IsKnot ⟨4,replayWord p⟩) (unit : jonesCoefficient ⟨4,replayWord p⟩ = oneCoefficient) :
    IsUnknot ⟨4,replayWord p⟩ := by
  obtain ⟨target, move, done⟩ := BraidMarkovReplay.checkTo_sound checked
  exact move.trans (covered_detects done (SingletonCut.isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit))

end Jones.FiveStrandTwelve
