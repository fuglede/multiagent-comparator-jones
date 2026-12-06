import Std.Data.HashMap
import Proofs.EKTClaspCandidateRepresentatives
import Proofs.EKTClaspDiagramRepresentatives
import Proofs.EKTClaspTwistTransport

/-!
Run with `lake env lean --run scripts/survey-ekt-dyadic-systems.lean`.
The optional arguments select the starting group and number of groups.
Groups are ordered by decreasing placement count, then by site indices.
Prefix the arguments with `points` to check the full Laurent polynomial
at the integer triples given by the dyadic systems.
Use `representatives` to check Artin equalities for those assignments as well.
Use `diagrams` to check for a shared planar reduction of each assignment
using at most two triangle moves between the passes of deletions.
-/

open Jones.EKT

private abbrev GroupData := List Int × List ClaspDyadicClass
private abbrev Placement := ClaspSite × ClaspSite × ClaspSite
private abbrev SurveyGroup := GroupData × Array Placement × Nat

private def siteIndex (p : ClaspSite) : Nat := 3 * p.1.val + p.2.val

private def surveyGroups : List SurveyGroup := Id.run do
  let gaps := List.finRange 3
  let cuts := List.finRange 9
  let sites : List ClaspSite := cuts.flatMap fun cut => gaps.map fun gap => (cut,gap)
  let origin (p : ClaspSite) := gaps.any fun i => claspSiteTransportCheck (0,i) p
  let rows := cuts.map fun cut => (cut,gaps.map fun gap =>
    let p : ClaspSite := (cut,gap)
    (p,claspSiteTripleFrontSamples p,origin p))
  let mut profiles : Std.HashMap (List Int) Bool := {}
  let mut groups : Std.HashMap GroupData (Array Placement × Nat) := {}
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
                  let (placements,first) := groups[group]?.getD (#[],index)
                  groups := groups.insert group (placements.push (p,q,r),min first index)
  return groups.toList.mergeSort (fun (_,sites,first) (_,sites',first') =>
    sites'.size < sites.size || (sites.size == sites'.size && first ≤ first'))

private def runDyadic (groups : List SurveyGroup) (start : Nat) : IO Unit := do
  let mut decisions : Std.HashMap (List Int × ClaspDyadicClass) Bool := {}
  let mut excluded := 0
  let mut tested := 0
  for ((key,classes),(placements,_)) in groups do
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
    let count := placements.size
    IO.println s!"Group {start+tested} {outcome} {count} placements"
    (← IO.getStdout).flush
    unless possible do
      excluded := excluded + count
    tested := tested + 1
  IO.println s!"Tested {tested} groups and excluded {excluded} placements"

private inductive PointCheck where
  | laurent
  | representatives
  | diagrams

private def runPoints (groups : List SurveyGroup) (start : Nat) (check : PointCheck) : IO Unit := do
  let mut cache : Std.HashMap (List Int × ClaspDyadicClass) (Option (List TwistPoint)) := {}
  let mut tested := 0
  let mut dyadicExcluded := 0
  let mut laurentExcluded := 0
  let mut unit := 0
  let mut unresolved := 0
  let mut represented := 0
  let mut unmatched := 0
  for ((key,classes),(placements,_)) in groups do
    let mut lowerRank := false
    let mut candidates := []
    for cls@((a,b,c),writhe) in classes do
      let query := (key,cls)
      let points := match cache[query]? with
        | some saved => saved
        | none => claspDyadicPoints? key a b c writhe
      cache := cache.insert query points
      match points with
      | none => lowerRank := true
      | some pts => candidates := pts.map (fun point => (writhe,point)) ++ candidates
    if lowerRank then
      unresolved := unresolved + placements.size
      IO.println s!"Group {start+tested} has lower-rank systems at {placements.size} placements"
    else if candidates.isEmpty then
      dyadicExcluded := dyadicExcluded + placements.size
      IO.println s!"Group {start+tested} excluded at two ({placements.size} placements)"
    else
      let mut matched := 0
      let mut assignments := 0
      for (p,q,r) in placements do
        let clasp := claspAtSites p q r
        let points := candidates.filterMap fun (writhe,(x,y,z)) =>
          if clasp.checkUnitByTransfer x y z (writhe.value x y z) then some (x,y,z) else none
        let points := points.eraseDups
        let wordCheck := match check with
          | .laurent => none
          | .representatives => some fun word => (claspRepresentative? word).isSome
          | .diagrams => some fun word => checkClaspDiagramReduction word 2
        if let some test := wordCheck then
          for point in points do
            if test (clasp.wordAtLengths point) then
              represented := represented + 1
            else
              unmatched := unmatched + 1
              IO.println s!"Unmatched assignment {p} {q} {r} {point}"
        let count := points.length
        if count > 0 then
          matched := matched + 1
          assignments := assignments + count
      laurentExcluded := laurentExcluded + (placements.size - matched)
      unit := unit + matched
      IO.println s!"Group {start+tested} has {assignments} assignments at {matched} of {placements.size} placements"
    (← IO.getStdout).flush
    tested := tested + 1
  IO.println s!"Tested {tested} groups: {dyadicExcluded} excluded at two, {laurentExcluded} excluded by Laurent transfer, {unit} with unit assignments, {unresolved} unresolved"
  match check with
  | .laurent => pure ()
  | .representatives =>
    IO.println s!"{represented} assignments matched a checked representative, {unmatched} unmatched"
  | .diagrams =>
    IO.println s!"{represented} assignments passed the planar reduction check, {unmatched} unmatched"

def main (args : List String) : IO Unit := do
  let (pointsMode,range) : Option PointCheck × List String := match args with
    | "points" :: range => (some .laurent,range)
    | "representatives" :: range => (some .representatives,range)
    | "diagrams" :: range => (some .diagrams,range)
    | _ => (none,args)
  let (start,limit) ← match range with
    | [] => pure (0,12)
    | [a,b] =>
      match a.toNat?, b.toNat? with
      | some start, some limit => pure (start,limit)
      | _, _ => throw (IO.userError "The starting group and group count must be natural numbers")
    | _ => throw (IO.userError "Supply a starting group and group count")
  let ordered := surveyGroups
  let remaining := ordered.foldl (fun total (_,sites,_) => total + sites.size) 0
  IO.println s!"{ordered.length} groups covering {remaining} remaining placements"
  (← IO.getStdout).flush
  let groups := (ordered.drop start).take limit
  match pointsMode with
  | none => runDyadic groups start
  | some check => runPoints groups start check
