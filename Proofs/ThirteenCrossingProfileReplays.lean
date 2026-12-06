import Proofs.ThirteenCrossingProfileBatches
import Proofs.BraidMarkovReplay
import Proofs.BoundaryPowerReduction

/-! Check a list of explicit shortenings independently of signed cover enumeration. -/

namespace Jones.ThirteenCrossing

abbrev ShorteningTable (n : Nat) := List (BraidWord n × List BraidMarkovReplay.Edit)

def checkReplayTableFor (target : Braid → Bool) (table : ShorteningTable n) : Bool :=
  table.all fun (w, edits) => BraidMarkovReplay.checkTo ⟨n,w⟩ target edits

theorem checkReplayTableFor_append (target : Braid → Bool) (left right : ShorteningTable n) :
    checkReplayTableFor target (left ++ right) =
      (checkReplayTableFor target left && checkReplayTableFor target right) := by
  simp only [checkReplayTableFor, List.all_append]

/-- Every listed replay ends at a word within the verified twelve-crossing bound. -/
def checkShorteningTable (table : ShorteningTable n) : Bool :=
  checkReplayTableFor (fun b => decide (b.word.length ≤ 12)) table

theorem checkShorteningTable_append (left right : ShorteningTable n) :
    checkShorteningTable (left ++ right) =
      (checkShorteningTable left && checkShorteningTable right) :=
  checkReplayTableFor_append _ _ _

/-- A replay may reach either the twelve-crossing bound or the three-strand theorem. -/
def checkDetectionReplayTable (table : ShorteningTable n) : Bool :=
  checkReplayTableFor (fun b => decide (b.word.length ≤ 12 ∨ b.gaps ≤ 2)) table

theorem checkDetectionReplayTable_append (left right : ShorteningTable n) :
    checkDetectionReplayTable (left ++ right) =
      (checkDetectionReplayTable left && checkDetectionReplayTable right) :=
  checkReplayTableFor_append _ _ _

/-- The signed enumeration only needs to check membership in the replay table. -/
def listedShortening (table : ShorteningTable n) (w : BraidWord n) : Bool :=
  decide (w ∈ table.map Prod.fst)

/-- A listed replay transfers any detection result at its checked target. -/
theorem listedReplay_sound (target : Braid → Bool)
    (detects : ∀ b, target b = true → IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b)
    (table : ShorteningTable n) (checked : checkReplayTableFor target table = true)
    (w : BraidWord n) (accepted : listedShortening table w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  have member : w ∈ table.map Prod.fst := of_decide_eq_true accepted
  obtain ⟨⟨word,edits⟩,listed,rfl⟩ := List.mem_map.mp member
  have replay := List.all_eq_true.mp checked (word,edits) listed
  obtain ⟨small,move,size⟩ := BraidMarkovReplay.checkTo_sound replay
  exact move.trans (detects small size
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

theorem listedShortening_sound (table : ShorteningTable n) (checked : checkShorteningTable table = true)
    (w : BraidWord n) (accepted : listedShortening table w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ :=
  listedReplay_sound _ (fun b size => TwelveCrossing.detects_for_word_length_le_twelve b
    (of_decide_eq_true size)) table checked w accepted knot unit

theorem listedDetectionReplay_sound (table : ShorteningTable n)
    (checked : checkDetectionReplayTable table = true) (w : BraidWord n)
    (accepted : listedShortening table w = true) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  refine listedReplay_sound _ ?_ table checked w accepted knot unit
  intro b size bKnot bUnit
  rcases of_decide_eq_true size with short | narrow
  · exact TwelveCrossing.detects_for_word_length_le_twelve b short bKnot bUnit
  · exact TL₃.detectsUnknot_of_gaps_le_two b narrow bUnit

theorem listedReversedDetectionReplay_sound (table : ShorteningTable n)
    (checked : checkDetectionReplayTable table = true) (w : BraidWord n)
    (accepted : listedShortening table w.reverse = true) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  open BraidOrderSymmetry in
  apply (isUnknot_reverseWord_iff ⟨n,w⟩).mp
  exact listedDetectionReplay_sound table checked w.reverse accepted
    ((isKnot_reverseWord_iff ⟨n,w⟩).mpr knot) ((jonesCoefficient_reverseWord ⟨n,w⟩).trans unit)

private def crossingCode (c : Crossing n) : Nat :=
  2 * c.index.val + match c.sign with | .positive => 1 | .negative => 2

private theorem crossingCode_bounds (c : Crossing n) :
    0 < crossingCode c ∧ crossingCode c < 2*n+1 := by
  obtain ⟨i,s⟩ := c
  have index := i.isLt
  cases s <;> simp only [crossingCode] <;> omega

private theorem crossingCode_injective {a b : Crossing n} (same : crossingCode a = crossingCode b) : a = b := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  cases s <;> cases t <;> simp only [crossingCode] at same
  all_goals first | omega | have index : i = j := Fin.ext (by omega); subst j; rfl

/-- Each crossing contributes one nonzero digit of a signed braid word. -/
def replayWordCode : BraidWord n → Nat
  | [] => 0
  | c :: w => crossingCode c + (2*n+1) * replayWordCode w

theorem replayWordCode_injective : ∀ {w v : BraidWord n}, replayWordCode w = replayWordCode v → w = v := by
  intro w
  induction w with
  | nil =>
    intro v same
    cases v with
    | nil => rfl
    | cons c v =>
      have positive := (crossingCode_bounds c).1
      simp only [replayWordCode] at same
      omega
  | cons a w ih =>
    intro v same
    cases v with
    | nil =>
      have positive := (crossingCode_bounds a).1
      simp only [replayWordCode] at same
      omega
    | cons b v =>
      have digit := congrArg (fun x : Nat => x % (2*n+1)) same
      simp only [replayWordCode, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (crossingCode_bounds a).2, Nat.mod_eq_of_lt (crossingCode_bounds b).2] at digit
      have head := crossingCode_injective digit
      subst b
      simp only [replayWordCode] at same
      have tail := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*n+1) (Nat.add_left_cancel same)
      exact congrArg (a :: ·) (ih tail)

theorem listedShortening_of_code {table : ShorteningTable n} {w : BraidWord n}
    (member : replayWordCode w ∈ table.map (fun entry => replayWordCode entry.1)) :
    listedShortening table w = true := by
  obtain ⟨⟨source,replay⟩,listed,same⟩ := List.mem_map.mp member
  have word : source = w := replayWordCode_injective same
  subst source
  exact decide_eq_true (List.mem_map_of_mem listed)

/-- A successful lookup uses a code from the verified list of replay sources. -/
theorem mem_of_orderCodeLookup (rows : List (List Nat × List Nat)) (codes : List Nat)
    (encoded : (rows.map Prod.snd).flatten = codes) (r : List Nat) (key : Nat)
    (hit : ((rows.lookup r).getD []).contains key = true) : key ∈ codes := by
  cases found : rows.lookup r with
  | none => simp [found] at hit
  | some keys =>
    obtain ⟨before, _, split, _⟩ := List.lookup_eq_some_iff.mp found
    have row : (r, keys) ∈ rows := split ▸ List.mem_append_right before List.mem_cons_self
    have listed : key ∈ keys := List.contains_iff_mem.mp (by simpa [found] using hit)
    exact encoded ▸ List.mem_flatten.mpr ⟨keys, List.mem_map_of_mem row, listed⟩

/-- Encode each order's checked replay sources for the signed enumeration. -/
def replayTableCodes (tables : List (List Nat × ShorteningTable n)) : List (List Nat × List Nat) :=
  tables.map fun (order, table) => (order, table.map fun entry => replayWordCode entry.1)

theorem replayTableCodes_append (left right : List (List Nat × ShorteningTable n)) :
    replayTableCodes (left ++ right) = replayTableCodes left ++ replayTableCodes right := by
  simp only [replayTableCodes, List.map_append]

/-- Check a signing against the stored codes for its unsigned order. -/
def orderReplayShortens (codes : List (List Nat × List Nat)) (order : List Nat) : BraidWord n → Bool :=
  let wordCodes := (codes.lookup order).getD []
  fun word => wordCodes.contains (replayWordCode word)

private theorem lookup_replayTableCodes (tables : List (List Nat × ShorteningTable n)) (order : List Nat) :
    ((replayTableCodes tables).lookup order).getD [] =
      ((tables.lookup order).getD []).map (fun entry => replayWordCode entry.1) := by
  induction tables with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨_, _⟩ := row
    simp only [replayTableCodes, List.map_cons, List.lookup_cons]
    split <;> simp_all [replayTableCodes]

theorem orderReplayShortens_sound (tables : List (List Nat × ShorteningTable n))
    (checked : tables.all (fun (_, table) => checkShorteningTable table) = true)
    (codes : List (List Nat × List Nat)) (encoded : replayTableCodes tables = codes)
    (r : List Nat) (w : BraidWord n) (accepted : orderReplayShortens codes r w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  have tableChecked : checkShorteningTable ((tables.lookup r).getD []) = true := by
    cases found : tables.lookup r with
    | none => rfl
    | some table =>
      obtain ⟨before,_,split,_⟩ := List.lookup_eq_some_iff.mp found
      have listed : (r,table) ∈ tables := split ▸ List.mem_append_right before List.mem_cons_self
      exact List.all_eq_true.mp checked (r,table) listed
  have hit : replayWordCode w ∈ ((codes.lookup r).getD []) := List.contains_iff_mem.mp accepted
  rw [← encoded, lookup_replayTableCodes] at hit
  exact listedShortening_sound _ tableChecked w (listedShortening_of_code hit) knot unit

/-- Apply the signed block rule to a word within the thirteen-crossing bound. -/
def powerShortens (w : BraidWord n) : Bool :=
  decide (w.length ≤ 13) && BoundaryPower.cyclicCheck w

theorem powerShortens_sound (w : BraidWord n) (checked : powerShortens w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  obtain ⟨length,pattern⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨small,size,move⟩ := BoundaryPower.cyclicCheck_sound w pattern
  have limit : w.length ≤ 13 := of_decide_eq_true length
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve small (by omega)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

private def commutingSpan (w : BraidWord n) : Nat :=
  match w with
  | [] => 0
  | first :: tail =>
    (tail.takeWhile fun c =>
      first.index.val+1 < c.index.val || c.index.val+1 < first.index.val).length

/-- Try cancelling each crossing with the first crossing after its commuting span,
including spans that cross the cyclic seam. -/
def cyclicCancelShortens (w : BraidWord n) : Bool :=
  (List.range w.length).any fun cut =>
    let span := commutingSpan (w.drop cut ++ w.take cut)
    BraidReduction.checkTo w (fun v => decide (v.length ≤ 12)) [.cycle cut,.cancel 0 span]

theorem cyclicCancelShortens_sound (w : BraidWord n) (checked : cyclicCancelShortens w = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  obtain ⟨_,_,replay⟩ := List.any_eq_true.mp checked
  obtain ⟨small,move,size⟩ := BraidReduction.checkTo_sound replay
  exact move.trans (TwelveCrossing.detects_for_word_length_le_twelve _ (of_decide_eq_true size)
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

end Jones.ThirteenCrossing
