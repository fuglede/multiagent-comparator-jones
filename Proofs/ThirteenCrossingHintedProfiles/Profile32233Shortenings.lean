import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck0
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck1
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck2
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck3
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck4
import Proofs.ThirteenCrossingHintedProfiles.Profile32233ReplayCheck5

namespace Jones.ThirteenCrossing.HintedProfiles

private def replayTables32233 : List (List Nat × ShorteningTable 5) :=
  replayTables32233_0 ++ replayTables32233_1 ++ replayTables32233_2 ++ replayTables32233_3 ++ replayTables32233_4 ++ replayTables32233_5

private theorem replayTables32233_checked :
    replayTables32233.all (fun (_, table) => checkShorteningTable table) = true := by
  simp only [replayTables32233, List.all_append, replayTables32233_0_checked,
    replayTables32233_1_checked,
    replayTables32233_2_checked,
    replayTables32233_3_checked,
    replayTables32233_4_checked,
    replayTables32233_5_checked, Bool.and_self]

private def replayCodes32233 : List (List Nat × List Nat) :=
  replayCodes32233_0 ++ replayCodes32233_1 ++ replayCodes32233_2 ++ replayCodes32233_3 ++ replayCodes32233_4 ++ replayCodes32233_5

private theorem replayCodes32233_checked :
    replayTables32233.map (fun (r,table) => (r,table.map (fun entry => replayWordCode entry.1))) =
      replayCodes32233 := by
  simp only [replayTables32233, replayCodes32233, List.map_append, replayCodes32233_0_checked,
    replayCodes32233_1_checked,
    replayCodes32233_2_checked,
    replayCodes32233_3_checked,
    replayCodes32233_4_checked,
    replayCodes32233_5_checked]

private theorem lookup_replayCodes (tables : List (List Nat × ShorteningTable 5)) (r : List Nat) :
    ((tables.map (fun (p,table) => (p,table.map (fun entry => replayWordCode entry.1)))).lookup r).getD [] =
      ((tables.lookup r).getD []).map (fun entry => replayWordCode entry.1) := by
  induction tables with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨p,table⟩ := row
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all

def finish32233 (r : List Nat) : BraidWord 5 → Bool :=
  let codes := (replayCodes32233.lookup r).getD []
  fun w => codes.contains (replayWordCode w)

theorem finish32233_sound (r : List Nat) (w : BraidWord 5) (accepted : finish32233 r w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  have checked : checkShorteningTable ((replayTables32233.lookup r).getD []) = true := by
    cases found : replayTables32233.lookup r with
    | none => rfl
    | some table =>
      obtain ⟨before,_,split,_⟩ := List.lookup_eq_some_iff.mp found
      have listed : (r,table) ∈ replayTables32233 := split ▸ List.mem_append_right before List.mem_cons_self
      exact List.all_eq_true.mp replayTables32233_checked (r,table) listed
  have hit : replayWordCode w ∈ ((replayCodes32233.lookup r).getD []) :=
    List.contains_iff_mem.mp accepted
  rw [← replayCodes32233_checked, lookup_replayCodes] at hit
  exact listedShortening_sound _ checked w (listedShortening_of_code hit) knot unit

end Jones.ThirteenCrossing.HintedProfiles
