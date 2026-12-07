import Std.Data.HashMap
import Proofs.BraidRightReversing
import Proofs.EKTClaspIntegerEvaluation
import Proofs.EKTClaspPairProfiles
import Proofs.EKTClaspClassReduction

/-!
Survey three nonzero twist blocks with net magnitudes at most six.
The target bracket at A = 2 and writhe three is -2^9.
Run with `lake env lean --run scripts/survey-ekt-clasp-classes.lean`.
-/

open Jones Jones.EKT

private def cuts := List.finRange 9
private def gaps := List.finRange 3
private abbrev Profile := List Int

private def segment (p q : ClaspCut) : BraidWord 3 :=
  (claspWord.drop p.val).take (q.val-p.val)

private def transfer (p q : ClaspCut) (v : Array Int) : Array Int :=
  (segment p q).foldr scaledClaspStep v

private def project (gap : Fin 3) (v : Array Int) : Array Int × Array Int :=
  let g := scaledClaspStep ⟨gap,.positive⟩ v
  (Array.ofFn (fun (m : Fin 14) => -g[m.val]!-v[m.val]!),
   Array.ofFn (fun (m : Fin 14) => g[m.val]!-16*v[m.val]!))

-- The entries here have denominator (-17)^3 * 2^60 in the actual bracket.
private def siteProfiles : List (ClaspSite × ClaspSite × ClaspSite × Profile) :=
  let row := cuts.map (fun p => scaledClaspPrefix (claspWord.take p.val)) |>.toArray
  cuts.flatMap fun r =>
    let tail := scaledClaspVector (claspWord.drop r.val)
    gaps.flatMap fun k =>
      let (z₀,z₁) := project k tail
      (cuts.filter (· ≤ r)).flatMap fun q =>
        gaps.flatMap fun j =>
          let (y₀z₀,y₁z₀) := project j (transfer q r z₀)
          let (y₀z₁,y₁z₁) := project j (transfer q r z₁)
          (cuts.filter (· ≤ q)).flatMap fun p =>
            let atP := [y₀z₀,y₀z₁,y₁z₀,y₁z₁].map (transfer p q)
            gaps.map fun i =>
              let left := row[p.val]!
              let cf := atP.map fun a => (left.evaluate a,left.evaluate (scaledClaspStep ⟨i,.positive⟩ a))
              ((p,i),(q,j),(r,k),(cf.map (fun (a,b) => -a-b)) ++ cf.map (fun (a,b) => b-16*a))

private def insertTwists (p q r : ClaspSite) (x y z : List Sign) : BraidWord 3 :=
  claspWord.take p.1.val ++ twistBlock p.2 x ++ segment p.1 q.1 ++ twistBlock q.2 y ++
    segment q.1 r.1 ++ twistBlock r.2 z ++ claspWord.drop r.1.val

private structure Trial where
  -- The high bit selects a negative first block. The low bit selects the last.
  flip : Nat
  a : Nat
  b : Nat
  c : Nat
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int
  expected : Int

private def trials : List Trial :=
  (List.range 8).flatMap fun flip =>
  (List.range' 1 6).flatMap fun a =>
  (List.range' 1 6).flatMap fun b =>
  (List.range' 1 6).map fun c =>
    let negativeTwists := (if flip.testBit 2 then a else 0) +
      (if flip.testBit 1 then b else 0) + (if flip.testBit 0 then c else 0)
    -- Clear the three ratio denominators and remove the dominant channel powers.
    let exponent := 60 + 9 + 3*(a+b+c) - 2*negativeTwists
    let ratioSign (n : Nat) : Int := if n%2 == 0 then 1 else -1
    ⟨flip,a,b,c,2^(4*a),2^(4*b),2^(4*c),ratioSign a,ratioSign b,ratioSign c,
      ratioSign negativeTwists * 17^3 * 2^exponent⟩

private def Trial.hits (t : Trial) (p : Array Int) : Bool :=
  let cf (i : Nat) := p[i ^^^ t.flip]!
  t.x*(t.y*(t.z*cf 0 + t.w*cf 1) + t.v*(t.z*cf 2 + t.w*cf 3)) +
    t.u*(t.y*(t.z*cf 4 + t.w*cf 5) + t.v*(t.z*cf 6 + t.w*cf 7)) == t.expected

private def signature (w : BraidWord 3) : List (Nat × Bool) :=
  w.map fun c => (c.index.val,c.sign == .positive)

private def signs (negative : Bool) (magnitude : Nat) : List Sign :=
  List.replicate magnitude (if negative then .negative else .positive)

def main : IO Unit := do
  let mut profiles : Std.HashMap Profile (List (ClaspSite × ClaspSite × ClaspSite)) := {}
  for (p,q,r,row) in siteProfiles do
    profiles := profiles.insert row ((p,q,r) :: profiles[row]?.getD [])
  let trials := trials
  let mut successful := 0
  let mut placements := 0
  let mut words : Std.HashMap (List (Nat × Bool)) (BraidWord 3) := {}
  for (profile,sites) in profiles.toList do
    let row := profile.toArray
    for t in trials do
      if t.hits row then
        successful := successful + 1
        for (p,q,r) in sites do
          placements := placements + 1
          let w := insertTwists p q r (signs (t.flip.testBit 2) t.a)
            (signs (t.flip.testBit 1) t.b) (signs (t.flip.testBit 0) t.c)
          words := words.insert (signature w) w
  IO.println s!"{profiles.size} profiles, {successful} successful profile and twist combinations"
  IO.println s!"{placements} placements with {words.size} distinct clasp words"
  let mut counts := Array.replicate claspClassRepresentatives.length 0
  for (code,w) in words.toList do
    let some i := claspClassRepresentatives.findIdx?
      (Jones.SignedArtin.rightReverseWalkCheck w · 512)
      | throw (IO.userError s!"No representative for {code}")
    counts := counts.modify i (·+1)
  IO.println s!"Coverage by representative {counts.toList}"
