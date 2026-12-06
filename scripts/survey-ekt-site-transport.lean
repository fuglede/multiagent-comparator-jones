import Proofs.EKTClaspTwistTransport

/-!
Run with `lake env lean --run scripts/survey-ekt-site-transport.lean`.
Each accepted transport is justified by `claspSiteTransportCheck_sound`.
-/

open Jones.EKT

def main : IO Unit := do
  let gaps := List.finRange 3
  let sites : List ClaspSite := (List.finRange 9).flatMap fun cut => gaps.map fun gap => (cut,gap)
  let origin (p : ClaspSite) := gaps.find? fun i => claspSiteTransportCheck (0,i) p
  let mut placements := 0
  let mut combined := 0
  let mut firstCut := 0
  let mut additionalExclusions := 0
  let mut firstCutSurvivors := 0
  for p in sites do
    for q in sites do
      if p.1 ≤ q.1 then
        for r in sites do
          if q.1 ≤ r.1 then
            placements := placements + 1
            let combines := claspSiteTripleCombines p q r
            if combines then
              combined := combined + 1
            match origin p, origin q, origin r with
            | some i, some j, some k =>
              firstCut := firstCut + 1
              if firstCutGapOrders.contains (i,j,k) then
                if combines then
                  throw (IO.userError "A first-cut survivor also passed the two-site obstruction")
                firstCutSurvivors := firstCutSurvivors + 1
              else if !combines then
                additionalExclusions := additionalExclusions + 1
            | _, _, _ => pure ()
  IO.println s!"{placements} ordered three-site placements"
  IO.println s!"{combined} placements reduce to the two-site obstruction"
  IO.println s!"{firstCut} placements transport to the first cut"
  IO.println s!"{additionalExclusions} additional exclusions via the first-cut classification"
  IO.println s!"{firstCutSurvivors} placements transport to a distinct-gap first-cut order"
