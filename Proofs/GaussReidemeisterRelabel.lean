import Proofs.GaussReidemeisterEquivalence
import Proofs.SparseLaurent

/-! Reuse a planar reduction after changing crossing labels and the
starting visit. Renaming commutes with the existing local move checker. -/

namespace Jones.GaussReidemeister

theorem DiagramEquivalent.relabel {g h : Code} (path : DiagramEquivalent g h)
    (f : Nat → Nat) (inj : Function.Injective f) :
    DiagramEquivalent (g.relabel f) (h.relabel f) := by
  induction path with
  | refl g => exact .refl _
  | step move checked =>
    apply DiagramEquivalent.step (move.relabel f)
    rw [Move.apply_relabel f inj,checked]
    rfl
  | cycle u v => simpa [Code.relabel] using DiagramEquivalent.cycle (u.relabel f) (v.relabel f)
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private def labels (g : Code) : List Nat := (g.map Event.crossing).eraseDups

/-- Assign consecutive labels in order of first visit. -/
def Code.normalizeLabels (g : Code) : Code := g.relabel (labels g).idxOf

private theorem crossing_mem_labels (g : Code) {e : Event} (mem : e ∈ g) : e.crossing ∈ labels g :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem mem)

-- Extend both renamings injectively to labels outside the current code,
-- where a certificate may introduce fresh crossings.
private def encodeLabel (names : List Nat) (i : Nat) : Nat :=
  if i ∈ names then names.idxOf i else names.length+i

private theorem encodeLabel_inj (names : List Nat) : Function.Injective (encodeLabel names) := by
  intro a b eq
  by_cases ha : a ∈ names <;> by_cases hb : b ∈ names
  · simp only [encodeLabel,ite_eq_left ha,ite_eq_left hb] at eq
    have first := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have second := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    grind
  · have bound := List.idxOf_lt_length_of_mem ha
    simp [encodeLabel,ha,hb] at eq
    omega
  · have bound := List.idxOf_lt_length_of_mem hb
    simp [encodeLabel,ha,hb] at eq
    omega
  · simpa [encodeLabel,ha,hb] using eq

private def decodeLabel (names : List Nat) (i : Nat) : Nat :=
  if bound : i < names.length then names[i] else names.max?.getD 0 + 1 + i

private theorem decodeLabel_inj (names : List Nat) (nodup : names.Nodup) :
    Function.Injective (decodeLabel names) := by
  intro a b eq
  by_cases ha : a < names.length <;> by_cases hb : b < names.length
  · simp only [decodeLabel,dite_eq_left ha,dite_eq_left hb] at eq
    exact (nodup.getElem_inj (hi := ha) (hj := hb)).mp eq
  · have bound := List.le_max?_getD_of_mem (k := 0) (List.getElem_mem ha)
    simp [decodeLabel,ha,hb] at eq
    omega
  · have bound := List.le_max?_getD_of_mem (k := 0) (List.getElem_mem hb)
    simp [decodeLabel,ha,hb] at eq
    omega
  · simpa [decodeLabel,ha,hb] using eq

private theorem relabel_encode (g : Code) : g.relabel (encodeLabel (labels g)) = g.normalizeLabels := by
  simp only [Code.relabel,Code.normalizeLabels]
  apply List.map_inj_left.mpr
  intro e mem
  simp [Event.relabel,encodeLabel,crossing_mem_labels g mem]

private theorem relabel_decode (g : Code) : g.normalizeLabels.relabel (decodeLabel (labels g)) = g := by
  simp only [Code.relabel,Code.normalizeLabels,List.map_map,Function.comp_def]
  apply Eq.trans _ (List.map_id g)
  apply List.map_inj_left.mpr
  intro e mem
  have hit := crossing_mem_labels g mem
  have bound := List.idxOf_lt_length_of_mem hit
  have restored : decodeLabel (labels g) ((labels g).idxOf e.crossing) = e.crossing := by
    rw [decodeLabel,dite_eq_left bound,List.getElem_idxOf bound]
  cases e
  simp only [Event.relabel,id,restored]

private theorem reduces_of_normalizeLabels_eq {g h : Code} (matchLabels : g.normalizeLabels = h.normalizeLabels)
    (reduce : DiagramEquivalent h []) : DiagramEquivalent g [] := by
  have normalized := reduce.relabel (encodeLabel (labels h)) (encodeLabel_inj _)
  rw [relabel_encode,← matchLabels] at normalized
  have restored := normalized.relabel (decodeLabel (labels g)) (decodeLabel_inj _ (SparseLaurent.nodup_eraseDups _))
  change DiagramEquivalent (g.normalizeLabels.relabel (decodeLabel (labels g))) [] at restored
  rwa [relabel_decode] at restored

/-- Normalized codes from each cyclic choice of the first visit. -/
def cyclicLabelKeys (h : Code) : List Code :=
  (List.range (max 1 h.length)).map fun cut => Code.normalizeLabels (h.drop cut ++ h.take cut)

theorem cyclicLabelKey_reduces {g h : Code} (matched : g.normalizeLabels ∈ cyclicLabelKeys h)
    (reduce : DiagramEquivalent h []) : DiagramEquivalent g [] := by
  obtain ⟨cut,_,matchLabels⟩ := List.mem_map.mp matched
  apply reduces_of_normalizeLabels_eq matchLabels.symm
  have rotate := DiagramEquivalent.cycle (h.take cut) (h.drop cut)
  rw [List.take_append_drop] at rotate
  exact rotate.symm.trans reduce

/-- Compare two codes up to labels and a cyclic choice of first visit. -/
def cyclicLabelMatch (g h : Code) : Bool :=
  let key := g.normalizeLabels
  (cyclicLabelKeys h).any fun other => decide (key = other)

theorem cyclicLabelMatch_reduces {g h : Code} (matched : cyclicLabelMatch g h = true)
    (reduce : DiagramEquivalent h []) : DiagramEquivalent g [] := by
  obtain ⟨key,member,same⟩ := List.any_eq_true.mp matched
  exact cyclicLabelKey_reduces (of_decide_eq_true same ▸ member) reduce

private def deletionAt (pair : Event × Event) : Option Move :=
  let (a,b) := pair
  if a.crossing == b.crossing then some (.curl a.crossing)
  else if a.over && b.over && a.positive != b.positive then some (.bigon a.crossing b.crossing)
  else none

private def nextDeletion (g : Code) : Option Code :=
  (g.zip (g.drop 1 ++ g.take 1)).findSome? fun pair =>
    (deletionAt pair).bind (Move.apply g)

private theorem nextDeletion_sound {g h : Code} (found : nextDeletion g = some h) : DiagramEquivalent g h := by
  obtain ⟨pair,_,result⟩ := List.exists_of_findSome?_eq_some found
  cases choice : deletionAt pair with
  | none => simp [choice] at result
  | some move => exact .step move (by simpa [choice] using result)

/-- Delete the first available curl or bigon at each step. -/
def deleteGreedy (g : Code) : Nat → Code
  | 0 => g
  | fuel+1 => match nextDeletion g with
    | none => g
    | some h => deleteGreedy h fuel

theorem deleteGreedy_sound (g : Code) (fuel : Nat) : DiagramEquivalent g (deleteGreedy g fuel) := by
  induction fuel generalizing g with
  | zero => exact .refl _
  | succ fuel ih =>
    cases found : nextDeletion g with
    | none => simpa [deleteGreedy,found] using DiagramEquivalent.refl g
    | some h => simpa [deleteGreedy,found] using (nextDeletion_sound found).trans (ih h)

/-- Compare the two codes after greedy curl and bigon deletions. -/
def sharesReduction (g h : Code) (fuel : Nat) : Bool :=
  cyclicLabelMatch (deleteGreedy g fuel) (deleteGreedy h fuel)

theorem sharesReduction_sound {g h : Code} {fuel : Nat} (matched : sharesReduction g h fuel = true)
    (reduce : DiagramEquivalent h []) : DiagramEquivalent g [] :=
  (deleteGreedy_sound g fuel).trans
    (cyclicLabelMatch_reduces matched ((deleteGreedy_sound h fuel).symm.trans reduce))

private def triangleCandidates (g : Code) : List Move := Id.run do
  let visits := g.toArray
  let n := visits.size
  let find (e : Event) := visits.findIdx? fun v => v.crossing == e.crossing && v.over != e.over
  let mut candidates := []
  for i in [0:n] do
    let a := visits[i]!
    let b := visits[(i+1)%n]!
    if a.over && b.over && a.crossing != b.crossing then
      for forwardTop in [true,false] do
        let shared := if forwardTop then a else b
        let otherTop := if forwardTop then b else a
        if let some under := find shared then
          for forwardBottom in [true,false] do
            let j := if forwardBottom then (under+1)%n else (under+n-1)%n
            let otherBottom := visits[j]!
            if !otherBottom.over && otherBottom.crossing != shared.crossing &&
                otherBottom.crossing != otherTop.crossing then
              if let (some u,some v) := (find otherBottom,find otherTop) then
                let bottom := if forwardBottom then under else j
                if (u+1)%n == v then candidates := .triangle i bottom u :: candidates
                else if (v+1)%n == u then candidates := .triangle i bottom v :: candidates
  return candidates

/-- Try triangle moves by locating the other visits of adjacent crossings.
Every proposal is checked by `Move.apply`. -/
def triangleNeighbors (g : Code) : List Code :=
  (triangleCandidates g).filterMap (Move.apply g)

theorem triangleNeighbors_sound {g h : Code} (member : h ∈ triangleNeighbors g) : DiagramEquivalent g h := by
  obtain ⟨move,_,checked⟩ := List.mem_filterMap.mp member
  exact .step move checked

end Jones.GaussReidemeister
