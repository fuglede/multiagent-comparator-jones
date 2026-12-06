import Std.Data.HashMap
import Proofs.EKTClaspDyadicSystems
import Proofs.EKTClaspTwistTransport

/-!
Run with `lake env lean --run scripts/survey-ekt-dyadic-systems.lean`.
The optional arguments select the starting group and number of groups.
Groups are ordered by decreasing placement count, then by site indices.
-/

open Jones.EKT

private abbrev DyadicClass := (Int × Int × Int) × TwistEquation
private abbrev GroupData := List Int × List DyadicClass

private def siteIndex (p : ClaspSite) : Nat := 3 * p.1.val + p.2.val

def main (args : List String) : IO Unit := do
  let (start,limit) ← match args with
    | [] => pure (0,12)
    | [a,b] =>
      match a.toNat?, b.toNat? with
      | some start, some limit => pure (start,limit)
      | _, _ => throw (IO.userError "The starting group and group count must be natural numbers")
    | _ => throw (IO.userError "Supply a starting group and group count")
  let gaps := List.finRange 3
  let cuts := List.finRange 9
  let sites : List ClaspSite := cuts.flatMap fun cut => gaps.map fun gap => (cut,gap)
  let origin (p : ClaspSite) := gaps.any fun i => claspSiteTransportCheck (0,i) p
  let rows := cuts.map fun cut => (cut,gaps.map fun gap =>
    let p : ClaspSite := (cut,gap)
    (p,claspSiteTripleFrontSamples p,origin p))
  let mut profiles : Std.HashMap (List Int) Bool := {}
  let mut groups : Std.HashMap GroupData (Nat × Nat) := {}
  for q in sites do
    for r in sites do
      if q.1 ≤ r.1 then
        let suffix := claspSiteTripleTailSamples q r
        let laterFromFirst := origin q && origin r
        for (cut,fronts) in rows do
          if cut ≤ q.1 then
            let tail := claspSiteTripleCarrySamples cut q.1 suffix
            for (p,front,fromFirst) in fronts do
              unless claspSiteTripleCombines p q r || (fromFirst && laterFromFirst) do
                let key := claspSiteTripleProfileKeyFromSamples front tail
                let screened := match profiles[key]? with
                  | some found => found
                  | none => checkTripleTwistProfile (decodeClaspSiteTripleProfile key) 30
                profiles := profiles.insert key screened
                unless screened do
                  let classes := (claspAtSites p q r).representativeDyadicClasses
                  let index := (siteIndex p * 27 + siteIndex q) * 27 + siteIndex r
                  let group := (key,classes)
                  let (count,first) := groups[group]?.getD (0,index)
                  groups := groups.insert group (count+1,min first index)
  let ordered := groups.toList.mergeSort (fun (_,count,first) (_,count',first') =>
    count' < count || (count == count' && first ≤ first'))
  let remaining := ordered.foldl (fun total (_,count,_) => total + count) 0
  IO.println s!"{ordered.length} groups covering {remaining} remaining placements"
  (← IO.getStdout).flush
  let mut decisions : Std.HashMap (List Int × DyadicClass) Bool := {}
  let mut excluded := 0
  let mut tested := 0
  for ((key,classes),(count,_)) in (ordered.drop start).take limit do
    let mut possible := false
    for cls@((a,b,c),writhe) in classes do
      unless possible do
        let query := (key,cls)
        match decisions[query]? with
        | some supported => possible := supported
        | none =>
          possible := claspDyadicHasSystem key a b c writhe
          decisions := decisions.insert query possible
    let outcome := if possible then "retained" else "excluded"
    IO.println s!"Group {start+tested} {outcome} {count} placements"
    (← IO.getStdout).flush
    unless possible do
      excluded := excluded + count
    tested := tested + 1
  IO.println s!"Tested {tested} groups and excluded {excluded} placements"
