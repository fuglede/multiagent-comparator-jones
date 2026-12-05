import Proofs.SixExcessMatchingPruning
import Proofs.BraidReductionReplay
import Std.Data.HashSet

open Jones Jones.BraidReduction Jones.OverlapPartition

private def far (a b : Crossing n) : Bool :=
  a.index.val + 1 < b.index.val || b.index.val + 1 < a.index.val

private def visible (w : BraidWord n) : List (Nat × Crossing n × BraidWord n) :=
  w.zipIdx.filterMap fun (c,k) =>
    if (w.take k).all (far c) then some (k,c,w.take k ++ w.drop (k+1)) else none

private def editsAtFront (w : BraidWord n) : List (Edit n) :=
  (visible w).flatMap fun (k,a,tail) =>
    .exposeCycle k :: (visible tail).flatMap fun (l,b,tail') =>
      if b.index == a.index && b.sign == a.sign.flip then [.cancel k l]
      else if a.index.val+1 == b.index.val || b.index.val+1 == a.index.val then
        (visible tail').filterMap fun (m,c,_) =>
          if c.index == a.index && (b.sign == a.sign || b.sign == c.sign) then
            some (.braid k l m)
          else none
      else []

private def signature (w : BraidWord n) : Nat :=
  (List.range (n-1)).foldl (fun key i =>
    w.foldl (fun a c =>
      if c.index.val == i || c.index.val == i+1 then
        16*a + 1 + 2*c.index.val + (if c.sign == .positive then 0 else 1)
      else a) (16*key+15)) 1

private def target (w : BraidWord n) : Bool :=
  w.length ≤ 9 || (w.length ≤ n+6 && (List.finRange n).any fun i =>
    (w.map Crossing.index).count i == 1)

private def initial (source : BraidWord n) (insert : Bool) : List (List (Edit n)) :=
  if insert then (List.range source.length).flatMap fun k =>
    (List.finRange n).flatMap fun i => [[.cycle k,.insert i .positive],[.cycle k,.insert i .negative]]
  else [[]]

private def search (source : BraidWord n) (budget : Nat) (insert : Bool) : Option (List (Edit n)) := Id.run do
  let mut visited : Std.HashSet Nat := {}
  let mut queue : Array (BraidWord n × List (Edit n)) := #[]
  for edits in initial source insert do
    if let some w := editedWord source edits then
      let key := signature w
      if !visited.contains key then
        visited := visited.insert key
        queue := queue.push (w,edits.reverse)
  for i in [0:budget] do
    if h : i < queue.size then
      let (w,path) := queue[i]
      if target w then return some path.reverse
      for edit in editsAtFront w do
        if let some u := editedWord w [edit] then
          if target u then return some (edit :: path).reverse
          let key := signature u
          if !visited.contains key then
            visited := visited.insert key
            queue := queue.push (u,edit :: path)
    else return none
  return none

private def encode (w : BraidWord n) : List Int := w.map fun c =>
  ((c.index.val + 1 : Nat) : Int) * c.sign.exponent

private def showEdit : Edit n → String
  | .cycle k => s!".cycle {k}"
  | .exposeCycle k => s!".exposeCycle {k}"
  | .braid i j k => s!".braid {i} {j} {k}"
  | .cancel i j => s!".cancel {i} {j}"
  | .insert i s => s!".insert {i.val} {if s == .positive then ".positive" else ".negative"}"

private def showPath (path : List (Edit n)) : String :=
  "[" ++ String.intercalate "," (path.map showEdit) ++ "]"

private def scan (n budget inserts : Nat) : IO Unit := do
  let words := sixExcessWordsAtTwo n
  let mut certified : Array (String × String) := #[]
  let mut missing : Array (List Int) := #[]
  let mut inserted := 0
  for word in words do
    let easy := search word budget false
    let path := easy.orElse fun _ => if inserts > 0 then search word inserts true else none
    if let some edits := path then
      if !(checkTo word target edits) then throw (IO.userError "A proposed path failed replay")
      if easy.isNone then inserted := inserted + 1
      certified := certified.push (reprStr (encode word),showPath edits)
    else
      missing := missing.push (encode word)
  IO.FS.writeFile s!".lake/recipes-{n}.txt" (String.intercalate "\n" <| certified.toList.map fun (w,p) => s!"  ({w},{p}),")
  IO.FS.writeFile s!".lake/missing-{n}.txt" (reprStr missing.toList)
  IO.println s!"gaps {n}; input {words.length}; reductions {certified.size}; with insertion {inserted}; remaining {missing.size}"

def main (args : List String) : IO Unit :=
  match args with
  | [n,budget,inserts] => scan n.toNat! budget.toNat! inserts.toNat!
  | _ => throw (IO.userError "usage: gaps budget insertionBudget")
