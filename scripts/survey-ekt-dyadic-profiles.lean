import Std.Data.HashMap
import Proofs.EKTClaspTripleProfiles
import Proofs.EKTClaspTwistTransport

/-!
Run with `lake env lean --run scripts/survey-ekt-dyadic-profiles.lean`.
Equal integer keys have equal rational profiles by
`decodeClaspSiteTripleProfile_correct`. A passing test excludes all
signed twist lengths by `claspSiteTripleProfile_nonunit`.
-/

open Jones.EKT

def main : IO Unit := do
  let gaps := List.finRange 3
  let cuts := List.finRange 9
  let sites : List ClaspSite := cuts.flatMap fun cut => gaps.map fun gap => (cut,gap)
  let origin (p : ClaspSite) := gaps.any fun i => claspSiteTransportCheck (0,i) p
  let rows := cuts.map fun cut => (cut,gaps.map fun gap =>
    let p : ClaspSite := (cut,gap)
    (p,claspSiteTripleFrontSamples p,origin p))
  let mut profiles : Std.HashMap (List Int) (Nat × Nat) := {}
  for q in sites do
    for r in sites do
      if q.1 ≤ r.1 then
        let suffix := claspSiteTripleTailSamples q r
        let laterFromFirst := origin q && origin r
        for (cut,fronts) in rows do
          if cut ≤ q.1 then
            let tail := claspSiteTripleCarrySamples cut q.1 suffix
            for (p,front,fromFirst) in fronts do
              let key := claspSiteTripleProfileKeyFromSamples front tail
              let alreadyCovered := claspSiteTripleCombines p q r || (fromFirst && laterFromFirst)
              let (total,remaining) := profiles[key]?.getD (0,0)
              profiles := profiles.insert key (total+1,remaining+(if alreadyCovered then 0 else 1))
  IO.println s!"{profiles.size} distinct rational profiles"
  (← IO.getStdout).flush
  let fuel := 30
  let mut accepted := 0
  let mut excluded := 0
  let mut additional := 0
  for (key,(total,remaining)) in profiles.toList do
    if checkTripleTwistProfile (decodeClaspSiteTripleProfile key) fuel then
      accepted := accepted + 1
      excluded := excluded + total
      additional := additional + remaining
  IO.println s!"Fuel {fuel} certifies {accepted} profiles and excludes {excluded} placements"
  IO.println s!"{additional} exclusions beyond the Artin transport and first-cut results"
