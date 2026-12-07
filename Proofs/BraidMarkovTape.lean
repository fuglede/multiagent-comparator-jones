import Proofs.BraidCompactTransport
import Proofs.BraidMarkovReplay
import Proofs.BraidRowRotation
import Proofs.BraidWindowReplay

/-! An executable certificate made from word edits, conjugacies,
row rotations, exchanges, and destabilizations. -/

namespace Jones.BraidMarkovTape

/-- Generator numbers in a trace are one-based, with sign. -/
def crossing (n : Nat) (i : Int) : Option (Crossing n) :=
  if valid : i ≠ 0 ∧ i.natAbs ≤ n then
    some ⟨⟨i.natAbs-1, by
      have nonzero := Int.natAbs_pos.mpr valid.1
      have bounded := valid.2
      omega⟩,if i < 0 then .negative else .positive⟩
  else none

def word (n : Nat) (letters : List Int) : Option (BraidWord n) :=
  letters.mapM (crossing n)

structure Interval where
  length : Nat
  replacement : Option (List Int)
  nextFrame : List Int

inductive Edit where
  | cycle (cut : Nat)
  | patch (start length : Nat) (replacement : List Int) (fuel : Nat)
  | insertDistant (start length : Nat) (letter : Int)
  | transport (frame : List Int) (intervals : List Interval) (fuel : Nat)
  | row (edit : BraidRowRotation.Edit)
  | inverseRow (edit : BraidRowRotation.Edit)
  | exchange (first second : Nat) (left : Bool)
  | trim (cut : Nat) (left : Bool)

private def interval (n : Nat) (i : Interval) : Option (BraidCompactTransport.Interval n) := do
  let replacement ← match i.replacement with
    | none => pure none
    | some letters => (word n letters).map some
  let next ← word n i.nextFrame
  return ⟨i.length,replacement,next⟩

private def reached {w : BraidWord n} (result : Option (BraidReduction.Reached w)) :
    Option {target : Braid // MarkovEquivalent ⟨n,w⟩ target} :=
  result.map fun next => ⟨⟨n,next.target⟩,next.sound⟩

def apply : (source : Braid) → Edit → Option {target : Braid // MarkovEquivalent source target}
  | ⟨_,w⟩, .cycle cut => reached (BraidWindowReplay.apply w (.cycle cut))
  | ⟨n,w⟩, .patch start length letters fuel => do
    let replacement ← word n letters
    reached (BraidWindowReplay.apply w (.replace start length replacement fuel))
  | ⟨n,w⟩, .insertDistant start length letter => do
    let c ← crossing n letter
    reached (BraidWindowReplay.apply w (.insertDistant start length c))
  | ⟨n,w⟩, .transport frame steps fuel => do
    let bridge ← word n frame
    let intervals ← steps.mapM (interval n)
    reached (BraidCompactTransport.apply w bridge intervals fuel)
  | ⟨_,w⟩, .row edit => reached (BraidRowRotation.apply w edit)
  | ⟨_,w⟩, .inverseRow edit => reached (BraidRowRotation.undo w edit)
  | b, .exchange first second left => BraidMarkovReplay.applyEdit b (.exchange first second left)
  | b, .trim cut left => BraidMarkovReplay.applyEdit b (.trim cut left)

def replay (source : Braid) : List Edit → Option {target : Braid // MarkovEquivalent source target}
  | [] => some ⟨source,.refl _⟩
  | edit :: edits => do
    let first ← apply source edit
    let rest ← replay first.val edits
    return ⟨rest.val,first.property.trans rest.property⟩

private def applyWord (source : Braid) (edit : Edit) : Option Braid :=
  match source,edit with
  | ⟨n,w⟩, .transport frame steps fuel => do
    let bridge ← word n frame
    let intervals ← steps.mapM (interval n)
    (BraidCompactTransport.applyWords w bridge intervals fuel).map (fun v => ⟨n,v⟩)
  | ⟨n,w⟩, .row edit => (BraidRowRotation.applyWords w edit).map (fun v => ⟨n,v⟩)
  | ⟨n,w⟩, .inverseRow edit => (BraidRowRotation.undoWords w edit).map (fun v => ⟨n,v⟩)
  | b,e => (apply b e).map Subtype.val

private theorem applyWord_eq (source : Braid) (edit : Edit) :
    applyWord source edit = (apply source edit).map Subtype.val := by
  obtain ⟨n,w⟩ := source
  cases edit <;> try rfl
  case transport frame steps fuel =>
    cases parsed : word n frame with
    | none => simp [applyWord,apply,parsed]
    | some bridge =>
      cases cuts : steps.mapM (interval n) with
      | none => simp [applyWord,apply,parsed,cuts]
      | some intervals =>
        simp only [applyWord,apply,parsed,cuts,bind,Option.bind,
          BraidCompactTransport.applyWords_eq,reached,Option.map_map,Function.comp_def]
  case row edit =>
    simp only [applyWord,apply,BraidRowRotation.applyWords_eq,reached,Option.map_map,Function.comp_def]
  case inverseRow edit =>
    simp only [applyWord,apply,BraidRowRotation.undoWords_eq,reached,Option.map_map,Function.comp_def]

/-- Carry only the current word when evaluating a trace. -/
def replayWords (source : Braid) : List Edit → Option Braid
  | [] => some source
  | edit :: edits => do
    let first ← applyWord source edit
    replayWords first edits

theorem replayWords_eq (source : Braid) (edits : List Edit) :
    replayWords source edits = (replay source edits).map Subtype.val := by
  induction edits generalizing source with
  | nil => rfl
  | cons edit edits ih =>
    cases done : apply source edit with
    | none => simp [replayWords,replay,applyWord_eq,done]
    | some first =>
      simp only [replayWords,replay,applyWord_eq,done,Option.map_some,bind,
        Option.bind]
      rw [ih]
      cases replay first.val edits <;> rfl

private def wordMatches (a b : Braid) : Bool :=
  if same : a.gaps = b.gaps then decide ((same ▸ a.word) = b.word) else false

private theorem wordMatches_eq {a b : Braid} (checked : wordMatches a b = true) : a = b := by
  obtain ⟨n,u⟩ := a
  obtain ⟨m,v⟩ := b
  by_cases same : n = m
  · subst m
    have sameWord : u = v := by simpa [wordMatches] using checked
    subst v
    rfl
  · simp [wordMatches,same] at checked

/-- Check an entire trace against an explicit endpoint. -/
def check (source target : Braid) (edits : List Edit) : Bool :=
  (replayWords source edits).any fun r => wordMatches r target

theorem check_sound {source target : Braid} {edits : List Edit}
    (checked : check source target edits = true) : MarkovEquivalent source target := by
  cases run : replay source edits with
  | none => simp [check,replayWords_eq,run] at checked
  | some result =>
    have same : result.val = target := wordMatches_eq (by simpa [check,replayWords_eq,run] using checked)
    exact same ▸ result.property

private def asNat (i : Int) : Option Nat :=
  if 0 ≤ i then some i.toNat else none

private def asSide (i : Int) : Option Bool :=
  if i = 0 then some false else if i = 1 then some true else none

private def splitWord : List Int → Option (List Int × List Int)
  | n :: rest => do
    let length ← asNat n
    if length ≤ rest.length then some (rest.take length,rest.drop length) else none
  | [] => none

private def splitReplacement (tokens : List Int) : Option (Option (List Int) × List Int) :=
  match tokens with
  | -1 :: rest => some (none,rest)
  | _ => (splitWord tokens).map fun (letters,rest) => (some letters,rest)

private def decodeIntervals : Nat → List Int → Option (List Interval)
  | _, [] => some []
  | fuel+1, length :: rest => do
    let n ← asNat length
    let (replacement,tail) ← splitReplacement rest
    let (next,tail) ← splitWord tail
    return ⟨n,replacement,next⟩ :: (← decodeIntervals fuel tail)
  | 0, _ => none

private def rotation (a b c d e : Int) : Option BraidRowRotation.Edit :=
  return ⟨← asNat a,← asNat b,← asNat c,← asNat d,← asNat e⟩

/-- Read one instruction from a packed integer record. A transport
record lists its initial frame followed by the successive windows. -/
def decode : List Int → Option Edit
  | [0,k] => return .cycle (← asNat k)
  | 1 :: start :: length :: fuel :: letters =>
    return .patch (← asNat start) (← asNat length) letters (← asNat fuel)
  | [2,start,length,letter] => return .insertDistant (← asNat start) (← asNat length) letter
  | 3 :: fuel :: rest => do
    let (frame,tail) ← splitWord rest
    return .transport frame (← decodeIntervals tail.length tail) (← asNat fuel)
  | [4,a,b,c,d,e] => (rotation a b c d e).map Edit.row
  | [5,a,b,c,d,e] => (rotation a b c d e).map Edit.inverseRow
  | [6,a,b,left] => return .exchange (← asNat a) (← asNat b) (← asSide left)
  | [7,k,left] => return .trim (← asNat k) (← asSide left)
  | _ => none

def decodeTape (records : List (List Int)) : Option (List Edit) :=
  records.mapM decode

/-- Check packed instructions as ordinary braid edits. -/
def checkPacked (source target : Braid) (records : List (List Int)) : Bool :=
  (decodeTape records).any (check source target)

theorem checkPacked_sound {source target : Braid} {records : List (List Int)}
    (checked : checkPacked source target records = true) : MarkovEquivalent source target := by
  cases run : decodeTape records with
  | none => simp [checkPacked,run] at checked
  | some edits => exact check_sound (by simpa [checkPacked,run] using checked :
      check source target edits = true)

/-- Integer records stored least-significant digit first in base 65536.
The low bit encodes the sign and a terminal digit of one preserves
high zero digits. -/
structure Record where
  size : Nat
  code : Nat

private def signedDigit (digit : Nat) : Int :=
  if digit % 2 = 0 then (digit / 2 : Nat) else -(((digit / 2 : Nat) : Int) + 1)

private def unpack : Nat → Nat → Option (List Int)
  | 0, code => if code = 1 then some [] else none
  | size+1, code => do
    let tail ← unpack size (code / 65536)
    return signedDigit (code % 65536) :: tail

def decodeRecord (record : Record) : Option (List Int) :=
  unpack record.size record.code

def encodedBraid (gaps : Nat) (record : Record) : Option Braid := do
  let letters ← decodeRecord record
  let crossings ← word gaps letters
  return ⟨gaps,crossings⟩

def checkEncoded (source target : Braid) (records : List Record) : Bool :=
  (records.mapM decodeRecord).any (checkPacked source target)

theorem checkEncoded_sound {source target : Braid} {records : List Record}
    (checked : checkEncoded source target records = true) : MarkovEquivalent source target := by
  cases run : records.mapM decodeRecord with
  | none => simp [checkEncoded,run] at checked
  | some unpacked => exact checkPacked_sound (by simpa [checkEncoded,run] using checked :
      checkPacked source target unpacked = true)

end Jones.BraidMarkovTape
