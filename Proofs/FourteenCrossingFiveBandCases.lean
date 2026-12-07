import Proofs.FourteenCrossingFiveBandInitial
import Proofs.FourteenCrossingFiveBandFurther
import Proofs.FourteenCrossingFiveBand2642
import Proofs.FourteenCrossingFiveBand3263
import Proofs.FourteenCrossingFiveBand3362
import Proofs.FourteenCrossingFiveBand2462
import Proofs.FourteenCrossingFiveBand3632
import Proofs.FourteenCrossingFiveBandAdditionalCases
import Proofs.FourteenCrossingFiveBandMultiplicitySix
import Proofs.FourteenCrossingFiveBand2453A
import Proofs.FourteenCrossingFiveBand2453B
import Proofs.FourteenCrossingFiveBand2453C
import Proofs.FourteenCrossingFiveBand5423A
import Proofs.FourteenCrossingFiveBand5423B
import Proofs.FourteenCrossingFiveBand5423C
import Proofs.FourteenCrossingFiveBand5423D
import Proofs.FourteenCrossingFiveBand5423E
import Proofs.FourteenCrossingFiveBand5423F
import Proofs.FourteenCrossingFiveBand2543A
import Proofs.FourteenCrossingFiveBand2543B
import Proofs.FourteenCrossingFiveBand2543C
import Proofs.FourteenCrossingFiveBand5333A
import Proofs.FourteenCrossingFiveBand5333B
import Proofs.FourteenCrossingFiveBand5333C
import Proofs.FourteenCrossingFiveBand5333D
import Proofs.FourteenCrossingFiveBand5333E
import Proofs.FourteenCrossingFiveBand5522A
import Proofs.FourteenCrossingFiveBand5342A
import Proofs.FourteenCrossingFiveBand5342B
import Proofs.FourteenCrossingFiveBand5432
import Proofs.FourteenCrossingFiveBand4352A
import Proofs.FourteenCrossingFiveBand4352B
import Proofs.FourteenCrossingFiveBand4352C
import Proofs.FourteenCrossingFiveBand4352D
import Proofs.FourteenCrossingFiveBand4343
import Proofs.FourteenCrossingFiveBand4532
import Proofs.FourteenCrossingFiveBand3533
import Proofs.FourteenCrossingFiveBand4433
import Proofs.FourteenCrossingFiveBand4442
import Proofs.FourteenCrossingFiveBand2552
import Proofs.FourteenCrossingFiveBand3353
import Proofs.FourteenCrossingFiveBand3443
import Proofs.FourteenCrossingFiveBand3452
import Proofs.FourteenCrossingFiveBand3542

/-! Checked band replays for individual five-strand fourteen-crossing signings. -/

namespace Jones.FourteenCrossing.FiveBandCases

open AdjacentProjection SingletonCut ThirteenCrossing

private def cases : List Case :=
  initialCases ++ furtherCases ++ additionalCases ++ multiplicitySixCases ++ cases3632 ++ cases2462 ++
    cases2642 ++ cases3263 ++ cases3362 ++ cases2453A ++ cases2453B ++ cases2453C ++
    cases5423A ++ cases5423B ++ cases5423C ++ cases5423D ++ cases5423E ++ cases5423F ++
    cases2543A ++ cases2543B ++ cases2543C ++ cases5333A ++ cases5333B ++ cases5333C ++
    cases5333D ++ cases5333E ++ cases5522A ++ cases5342A ++ cases5342B ++ cases5432 ++
    cases4352A ++ cases4352B ++ cases4352C ++ cases4352D ++ cases4343 ++ cases4532 ++ cases3533 ++
    cases4433 ++
    cases4442 ++
    cases2552 ++
    cases3353 ++
    cases3443 ++
    cases3452 ++
    cases3542

private theorem cases_checked : cases.all Case.check = true := by
  simp only [cases, List.all_append, initialCases_checked, furtherCases_checked,
    additionalCases_checked, multiplicitySixCases_checked, cases3632_checked, cases2462_checked,
    cases2642_checked, cases3263_checked, cases3362_checked, cases2453A_checked, cases2453B_checked,
    cases2453C_checked, cases5423A_checked, cases5423B_checked, cases5423C_checked,
    cases5423D_checked, cases5423E_checked, cases5423F_checked, cases2543A_checked,
    cases2543B_checked, cases2543C_checked, cases5333A_checked, cases5333B_checked,
    cases5333C_checked, cases5333D_checked, cases5333E_checked, cases5522A_checked,
    cases5342A_checked, cases5342B_checked, cases5432_checked,
    cases4352A_checked, cases4352B_checked, cases4352C_checked, cases4352D_checked,
    cases4343_checked, cases4532_checked, cases3533_checked, cases4433_checked, cases4442_checked, cases2552_checked, cases3353_checked, cases3443_checked, cases3452_checked, cases3542_checked]
  rfl

def words : List (BraidWord 4) := cases.map Case.source

def signings : List Braid := words.map fun w => ⟨4,w⟩

theorem detects (b : Braid) (listed : b ∈ signings)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rw [signings,words,List.map_map] at listed
  obtain ⟨recipe,member,rfl⟩ := List.mem_map.mp listed
  have checked := List.all_eq_true.mp cases_checked recipe member
  obtain ⟨target,move,reached⟩ := BandMarkovReplay.checkFrom_sound checked
  exact move.trans (detects_at_shorteningTarget target reached (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit))

/-- Verify that each code names a word in one of the checked replay tables. -/
def checkCodes (replays : ShorteningTable 4) (entries : List (List Nat × List Nat)) : Bool :=
  let codes := (replays.map fun entry => replayWordCode entry.1) ++ words.map replayWordCode
  (entries.map Prod.snd).flatten.all codes.contains

/-- Check the five-strand order against only the replay codes indexed by that order. -/
def checkOrder (hints : List Nat → List LoweringHint) (entries : List (List Nat × List Nat))
    (r : List Nat) : Bool :=
  match entries.lookup r with
  | none => checkFivePackedOrderWith hints (fun _ => false) r
  | some codes => checkFivePackedOrderWith hints (fun w => codes.contains (replayWordCode w)) r

theorem detects_of_checkOrder {hints : List Nat → List LoweringHint}
    {replays : ShorteningTable 4} {entries : List (List Nat × List Nat)} {r : List Nat}
    (validReplays : checkReplayTableFor shorteningTarget replays = true)
    (validCodes : checkCodes replays entries = true) (checked : checkOrder hints entries r = true)
    {w : BraidWord 4} (eligible : w ∈ signedPackedCandidates 4 r (hints r))
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  have hit : ((entries.lookup r).getD []).contains (replayWordCode w) = true := by
    cases found : entries.lookup r with
    | none =>
      have reject : checkFivePackedOrderWith hints (fun _ => false) r = true := by
        simpa only [checkOrder,found] using checked
      cases covered_of_fivePackedOrderCheck reject eligible
    | some codes =>
      have accept : checkFivePackedOrderWith hints (fun v => codes.contains (replayWordCode v)) r = true := by
        simpa only [checkOrder,found] using checked
      exact covered_of_fivePackedOrderCheck accept eligible
  have indexed := mem_of_orderCodeLookup entries _ rfl r _ hit
  have certified := List.contains_iff_mem.mp (List.all_eq_true.mp validCodes _ indexed)
  rcases List.mem_append.mp certified with direct | band
  · exact listedReplay_sound shorteningTarget detects_at_shorteningTarget replays validReplays w
      (listedShortening_of_code direct) knot unit
  · obtain ⟨source,member,same⟩ := List.mem_map.mp band
    have sameWord := replayWordCode_injective same
    subst source
    exact detects _ (List.mem_map_of_mem member) knot unit

end Jones.FourteenCrossing.FiveBandCases
