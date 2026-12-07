import Proofs.BraidDualBandTrim
import Proofs.BraidReversal
import Proofs.EKTClaspBraid

/-! A checked signed band presentation of the EKT unit-Jones braid. -/

namespace Jones.EKT

open BraidDualBand

set_option maxRecDepth 8192

private def factor (low high : Nat) (sign : Sign)
    (bounds : low < high ∧ high ≤ 21 := by decide) : Factor 21 :=
  ⟨low,high-low-1,by omega,sign⟩

private def bandEdits : List (Edit 21) := [
  .shrink 12 0 0 (factor 7 9 .positive),
  .shrink 6 0 5 (factor 14 16 .negative),
  .shrink 46 0 0 (factor 11 13 .negative),
  .shrink 2 0 0 (factor 8 10 .positive),
  .shrink 69 0 13 (factor 11 13 .negative),
  .shrink 5 0 1 (factor 17 19 .positive),
  .shrink 10 0 1 (factor 13 15 .negative),
  .shrink 18 0 1 (factor 12 14 .negative),
  .shrink 5 0 0 (factor 7 9 .positive),
  .shrink 3 0 1 (factor 11 13 .negative),
  .shrink 35 17 17 (factor 19 21 .negative),
  .shrink 27 0 0 (factor 7 10 .positive),
  .shrink 4 0 9 (factor 13 16 .negative),
  .shrink 120 0 2 (factor 16 19 .positive),
  .shrink 8 0 1 (factor 12 15 .negative),
  .shrink 16 0 1 (factor 11 14 .negative),
  .shrink 41 0 17 (factor 18 21 .negative),
  .shrink 149 0 3 (factor 15 19 .positive),
  .shrink 6 0 1 (factor 11 15 .negative),
  .shrink 55 0 17 (factor 17 21 .negative),
  .shrink 208 0 17 (factor 16 21 .negative),
  .shrink 206 0 17 (factor 15 21 .negative),
  .shrink 204 0 17 (factor 14 21 .negative),
  .shrink 202 0 17 (factor 13 21 .negative),
  .shrink 200 0 17 (factor 12 21 .negative),
  .shrink 198 0 17 (factor 11 21 .negative),
  .triangle 10 0 (factor 6 7 .negative) (factor 5 7 .negative),
  .cancel 192 4,
  .triangle 99 0 (factor 11 12 .negative) (factor 10 12 .negative),
  .cancel 187 7,
  .triangle 78 0 (factor 8 9 .negative) (factor 7 9 .negative),
  .cancel 190 2,
  .triangle 16 0 (factor 8 9 .negative) (factor 7 9 .negative),
  .cancel 186 4,
  .triangle 29 0 (factor 17 18 .negative) (factor 16 18 .negative),
  .shrink 119 0 68 (factor 16 18 .positive),
  .triangle 69 0 (factor 18 19 .negative) (factor 16 19 .negative),
  .shrink 117 0 68 (factor 16 19 .positive),
  .triangle 69 0 (factor 19 20 .negative) (factor 16 20 .negative),
  .shrink 115 0 68 (factor 16 20 .positive),
  .triangle 83 0 (factor 8 9 .negative) (factor 7 9 .positive),
  .shrink 180 0 1 (factor 7 9 .negative),
  .triangle 2 0 (factor 9 10 .negative) (factor 7 10 .positive),
  .shrink 178 0 1 (factor 7 10 .negative),
  .triangle 23 0 (factor 8 9 .negative) (factor 7 9 .positive),
  .shrink 174 0 3 (factor 7 9 .negative),
  .triangle 4 0 (factor 9 10 .negative) (factor 7 10 .positive),
  .shrink 172 0 3 (factor 7 10 .negative),
  .triangle 48 0 (factor 13 14 .positive) (factor 13 15 .negative),
  .shrink 172 0 1 (factor 13 15 .positive),
  .triangle 1 0 (factor 13 16 .negative) (factor 15 16 .positive),
  .triangle 172 0 (factor 15 16 .negative) (factor 13 15 .positive),
  .triangle 3 0 (factor 11 13 .positive) (factor 11 12 .negative),
  .triangle 1 0 (factor 10 11 .positive) (factor 10 12 .negative),
  .triangle 1 0 (factor 11 12 .positive) (factor 10 11 .negative),
  .triangle 2 0 (factor 9 11 .positive) (factor 9 10 .negative),
  .triangle 172 0 (factor 9 10 .positive) (factor 10 11 .negative),
  .triangle 3 0 (factor 2 4 .positive) (factor 2 3 .negative),
  .triangle 2 0 (factor 4 6 .positive) (factor 4 5 .negative),
  .triangle 2 0 (factor 6 8 .positive) (factor 6 7 .negative),
  .triangle 169 0 (factor 2 3 .negative) (factor 3 4 .positive),
  .triangle 6 0 (factor 8 10 .negative) (factor 8 9 .negative),
  .triangle 169 0 (factor 4 5 .negative) (factor 5 6 .positive),
  .triangle 4 0 (factor 9 10 .negative) (factor 8 10 .negative),
  .triangle 3 0 (factor 1 3 .positive) (factor 1 2 .negative),
  .triangle 168 0 (factor 6 7 .negative) (factor 7 8 .positive),
  .triangle 2 0 (factor 8 10 .negative) (factor 8 9 .negative),
  .triangle 5 0 (factor 3 5 .positive) (factor 3 4 .negative),
  .triangle 168 0 (factor 8 9 .negative) (factor 9 10 .negative),
  .triangle 1 0 (factor 9 11 .positive) (factor 9 10 .negative),
  .triangle 2 0 (factor 1 2 .negative) (factor 2 3 .positive),
  .triangle 4 0 (factor 5 7 .positive) (factor 5 6 .negative),
  .triangle 167 0 (factor 9 10 .negative) (factor 10 11 .positive),
  .triangle 8 0 (factor 7 9 .positive) (factor 7 8 .negative),
  .triangle 169 0 (factor 3 4 .negative) (factor 4 5 .positive),
  .triangle 6 0 (factor 9 11 .positive) (factor 9 10 .negative),
  .triangle 169 0 (factor 5 6 .negative) (factor 6 7 .positive),
  .triangle 6 0 (factor 13 14 .negative) (factor 11 14 .negative),
  .triangle 169 0 (factor 7 8 .negative) (factor 8 9 .positive),
  .triangle 4 0 (factor 11 14 .negative) (factor 11 13 .negative),
  .triangle 1 3 (factor 10 11 .positive) (factor 10 13 .negative),
  .triangle 0 0 (factor 11 13 .negative) (factor 10 11 .positive),
  .triangle 172 0 (factor 11 13 .negative) (factor 13 14 .negative),
  .triangle 171 0 (factor 9 10 .negative) (factor 10 11 .positive),
  .triangle 2 0 (factor 13 14 .negative) (factor 11 14 .negative),
  .triangle 1 0 (factor 10 11 .positive) (factor 10 14 .negative),
  .triangle 9 0 (factor 0 2 .positive) (factor 0 1 .negative),
  .triangle 2 0 (factor 2 4 .positive) (factor 2 3 .negative),
  .triangle 162 0 (factor 11 14 .negative) (factor 10 11 .positive),
  .triangle 172 0 (factor 11 13 .negative) (factor 13 14 .negative),
  .triangle 1 1 (factor 13 15 .positive) (factor 13 14 .negative),
  .triangle 0 0 (factor 13 14 .negative) (factor 14 15 .positive),
  .triangle 9 0 (factor 0 1 .negative) (factor 1 2 .positive),
  .triangle 2 0 (factor 2 3 .negative) (factor 3 4 .positive),
  .triangle 1 0 (factor 4 5 .negative) (factor 3 5 .positive),
  .triangle 2 0 (factor 6 7 .negative) (factor 5 7 .positive),
  .triangle 1 0 (factor 7 8 .negative) (factor 5 8 .positive),
  .triangle 170 0 (factor 3 4 .positive) (factor 4 5 .negative),
  .triangle 2 0 (factor 6 8 .negative) (factor 6 7 .negative),
  .triangle 2 0 (factor 8 9 .negative) (factor 5 9 .positive),
  .triangle 171 0 (factor 7 8 .negative) (factor 6 8 .negative),
  .triangle 1 0 (factor 8 9 .negative) (factor 6 9 .negative),
  .triangle 1 0 (factor 5 6 .positive) (factor 6 9 .negative),
  .triangle 6 0 (factor 9 11 .negative) (factor 10 11 .positive),
  .triangle 6 0 (factor 12 13 .positive) (factor 12 14 .positive),
  .triangle 172 0 (factor 12 13 .positive) (factor 11 12 .negative),
  .triangle 168 0 (factor 10 11 .positive) (factor 9 10 .negative),
  .triangle 6 0 (factor 11 14 .positive) (factor 11 12 .negative),
  .triangle 4 0 (factor 5 7 .negative) (factor 5 6 .negative),
  .triangle 1 5 (factor 4 5 .positive) (factor 4 6 .negative),
  .triangle 172 0 (factor 4 5 .positive) (factor 4 7 .negative),
  .shrink 154 2 17 (factor 4 6 .positive),
  .triangle 18 0 (factor 4 6 .negative) (factor 6 7 .negative),
  .triangle 155 0 (factor 6 8 .negative) (factor 8 9 .negative),
  .triangle 12 0 (factor 11 12 .negative) (factor 12 14 .positive),
  .triangle 158 0 (factor 6 7 .negative) (factor 7 8 .negative)
]

private inductive Continuation where
  | fixed (edits : List (Edit 21))
  | exchange (strand : Nat)

private def furtherEdits : List Continuation := [
  .fixed [
    .triangle 1 0 (factor 8 9 .negative) (factor 7 9 .negative),
    .triangle 7 0 (factor 7 9 .positive) (factor 7 10 .negative),
    .shrink 165 0 4 (factor 7 10 .positive),
    .triangle 5 0 (factor 9 10 .positive) (factor 7 9 .negative),
    .triangle 1 4 (factor 6 7 .positive) (factor 6 9 .negative),
    .shrink 161 1 6 (factor 6 10 .positive),
    .triangle 9 0 (factor 11 13 .negative) (factor 12 13 .positive),
    .triangle 1 0 (factor 13 14 .positive) (factor 12 13 .positive)],
  .exchange 19,
  .exchange 21,
  .exchange 0,
  .fixed [
    .triangle 13 0 (factor 3 5 .negative) (factor 3 4 .negative),
    .triangle 1 6 (factor 2 3 .positive) (factor 2 4 .negative),
    .triangle 166 0 (factor 2 3 .positive) (factor 2 5 .negative),
    .shrink 141 0 24 (factor 2 4 .positive),
    .triangle 25 0 (factor 2 4 .negative) (factor 4 5 .negative)],
  .exchange 19,
  .exchange 21,
  .exchange 0,
  .fixed [
    .triangle 5 0 (factor 10 11 .negative) (factor 9 11 .negative),
    .triangle 15 0 (factor 5 6 .negative) (factor 4 6 .positive),
    .triangle 160 4 (factor 5 6 .negative) (factor 6 7 .negative),
    .triangle 164 0 (factor 5 6 .negative) (factor 4 6 .negative),
    .cancel 161 3,
    .triangle 158 0 (factor 9 10 .negative) (factor 10 11 .negative)]
]

private def continueReplay (source : List (Factor 21)) : List Continuation →
    Option {target : List (Factor 21) //
      MarkovEquivalent ⟨21,expandWord source⟩ ⟨21,expandWord target⟩}
  | [] => some ⟨source,.refl _⟩
  | e :: tail => do
    let step ← match e with
      | .fixed edits => replayFrom source edits
      | .exchange strand => BraidDualBand.exchange source strand
    let rest ← continueReplay step.val tail
    return ⟨rest.val,step.property.trans rest.property⟩

private def reflected : Braid := BraidOrderSymmetry.reflectWord unitCandidateBraid

private def checkedBands : Option {target : List (Factor 21) //
    MarkovEquivalent reflected ⟨21,expandWord target⟩} := do
  let first ← replayFrom (reflected.word.map Factor.fromCrossing) bandEdits
  let last ← continueReplay first.val furtherEdits
  have sound := first.property.trans last.property
  return ⟨last.val,by simpa only [expandWord_fromCrossings] using sound⟩

/-- The signed band factors are in the reflected strand order. -/
def unitCandidateBraidBands : List (Factor 21) := (checkedBands.map Subtype.val).getD []

set_option maxHeartbeats 3000000 in
private theorem checked : checkedBands.isSome ∧ unitCandidateBraidBands.length = 163 := by
  decide +kernel

theorem unitCandidateBraidBands_length : unitCandidateBraidBands.length = 163 := checked.2

theorem unitCandidateBraid_bands : MarkovEquivalent unitCandidateBraid
    (BraidOrderSymmetry.reflectWord ⟨21,expandWord unitCandidateBraidBands⟩) := by
  have move : MarkovEquivalent reflected ⟨21,expandWord unitCandidateBraidBands⟩ := by
    cases found : checkedBands with
    | none => have h := checked.1; simp [found] at h
    | some verified => simpa only [unitCandidateBraidBands,found,Option.map_some,Option.getD_some] using verified.property
  have flipped := BraidOrderSymmetry.markov_reflectWord move
  change MarkovEquivalent (BraidOrderSymmetry.reflectWord (BraidOrderSymmetry.reflectWord unitCandidateBraid)) _ at flipped
  rwa [BraidOrderSymmetry.reflectWord_twice] at flipped

end Jones.EKT
