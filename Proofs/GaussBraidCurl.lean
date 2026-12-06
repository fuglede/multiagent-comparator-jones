import Proofs.GaussBraidClosure
import Proofs.CyclicAdjacency
import Proofs.SingletonWidthReduction
import Proofs.BraidMarkovReplay
import Proofs.GaussReidemeisterRelabel

/-! A curl of a one-component braid closure exposes a singleton
generator and therefore a width-changing Markov move. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

private def followRows (rows : List (Crossing n × Nat)) (column : Nat) : Nat :=
  follow (rows.map fun row => row.1.index) column

private theorem followRows_append (front back : List (Crossing n × Nat)) (x : Nat) :
    followRows (front ++ back) x = followRows back (followRows front x) := by
  simp [followRows,follow,List.foldl_append]

private theorem strandVisits_append (front back : List (Crossing n × Nat)) (x : Nat) :
    strandVisits (front ++ back) x = strandVisits front x ++ strandVisits back (followRows front x) := by
  induction front generalizing x with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.cons_append,strandVisits,ih,List.append_assoc]
    rfl

private theorem swap_of_untouched (row : Crossing n) (x : Nat) (untouched : ¬ touchesColumn row x) :
    swap row.index.val x = x := by
  simp only [touchesColumn,not_or] at untouched
  simp [swap,untouched.1,untouched.2]

private theorem untouched_of_no_visits (rows : List (Crossing n × Nat)) (x : Nat)
    (empty : strandVisits rows x = []) : ∀ row ∈ rows, ¬ touchesColumn row.1 x := by
  induction rows generalizing x with
  | nil => simp
  | cons row rest ih =>
    rw [strandVisits,List.append_eq_nil_iff] at empty
    have untouched := (visitAt_eq_nil_iff row x).mp empty.1
    rw [swap_of_untouched row.1 x untouched] at empty
    exact fun next included => (List.mem_cons.mp included).elim (fun eq => eq ▸ untouched) (ih x empty.2 next)

private theorem followRows_of_no_visits (rows : List (Crossing n × Nat)) (x : Nat)
    (empty : strandVisits rows x = []) : followRows rows x = x := by
  induction rows generalizing x with
  | nil => rfl
  | cons row rest ih =>
    rw [strandVisits,List.append_eq_nil_iff] at empty
    have untouched := (visitAt_eq_nil_iff row x).mp empty.1
    change followRows rest (swap row.1.index.val x) = x
    rw [swap_of_untouched row.1 x untouched] at empty ⊢
    exact ih x empty.2

private theorem strandVisits_labels (rows : List (Crossing n × Nat)) (x : Nat) :
    ((strandVisits rows x).map Event.crossing).Sublist (rows.map Prod.snd) := by
  induction rows generalizing x with
  | nil => exact .slnil
  | cons row rest ih =>
    simp only [strandVisits,List.map_append,List.map_cons]
    unfold visitAt
    split
    · exact .cons_cons _ (ih _)
    · split
      · exact .cons_cons _ (ih _)
      · exact .cons _ (ih _)

private theorem strandVisits_label_mem {rows : List (Crossing n × Nat)} {x : Nat} {e : Event}
    (mem : e ∈ strandVisits rows x) : e.crossing ∈ rows.map Prod.snd :=
  (strandVisits_labels rows x).subset (List.mem_map_of_mem mem)

private theorem first_visit_prefix_empty (front back : List (Crossing n × Nat)) (x : Nat) (e : Event)
    (outside : e.crossing ∉ front.map Prod.snd)
    (first : (strandVisits (front ++ back) x).head? = some e) : strandVisits front x = [] := by
  rw [strandVisits_append,List.head?_append] at first
  cases h : (strandVisits front x).head? with
  | none => exact List.head?_eq_none_iff.mp h
  | some fromFront =>
    have same : fromFront = e := by simpa [h] using first
    exact False.elim (outside (same ▸ strandVisits_label_mem (List.mem_of_head? h)))

private theorem last_visit_suffix_empty (front back : List (Crossing n × Nat)) (x : Nat) (e : Event)
    (outside : e.crossing ∉ back.map Prod.snd)
    (last : (strandVisits (front ++ back) x).getLast? = some e) :
    strandVisits back (followRows front x) = [] := by
  rw [strandVisits_append,List.getLast?_append] at last
  cases h : (strandVisits back (followRows front x)).getLast? with
  | none => exact List.getLast?_eq_none_iff.mp h
  | some fromBack =>
    have same : fromBack = e := by simpa [h] using last
    exact False.elim (outside (same ▸ strandVisits_label_mem (List.mem_of_getLast? h)))

private theorem first_visit_touches_column (front back : List (Crossing n × Nat)) (marked : Crossing n × Nat)
    (x : Nat) (e : Event) (label : e.crossing = marked.2)
    (before : marked.2 ∉ front.map Prod.snd) (after : marked.2 ∉ back.map Prod.snd)
    (first : (strandVisits (front ++ marked::back) x).head? = some e) :
    touchesColumn marked.1 x ∧ ∀ row ∈ front, ¬ touchesColumn row.1 x := by
  have empty := first_visit_prefix_empty front (marked::back) x e (label ▸ before) first
  refine ⟨?_,untouched_of_no_visits front x empty⟩
  rw [strandVisits_append,empty,List.nil_append,followRows_of_no_visits front x empty] at first
  apply Classical.byContradiction
  intro untouched
  have included := List.mem_of_head? first
  rw [strandVisits,(visitAt_eq_nil_iff marked x).mpr untouched,List.nil_append] at included
  exact after (label ▸ strandVisits_label_mem included)

private theorem after_last_visit_untouched (front back : List (Crossing n × Nat))
    (x : Nat) (e : Event) (outside : e.crossing ∉ back.map Prod.snd)
    (last : (strandVisits (front ++ back) x).getLast? = some e) :
    ∀ row ∈ back, ¬ touchesColumn row.1 (followRows (front ++ back) x) := by
  have empty := last_visit_suffix_empty front back x e outside last
  rw [followRows_append,followRows_of_no_visits back _ empty]
  exact untouched_of_no_visits back _ empty

private theorem linear_orbitPairs {f : Nat → Nat} {start k x y : Nat}
    (member : (x,y) ∈ linearPairs (orbitPrefix f start k)) : y = f x := by
  induction k generalizing start with
  | zero => simp [orbitPrefix,linearPairs] at member
  | succ k ih =>
    rw [orbitPrefix,linearPairs_cons] at member
    rcases List.mem_append.mp member with first | tail
    · cases k with
      | zero => simp [orbitPrefix] at first
      | succ k =>
        have eq : (x,y) = (start,f start) := by simpa [orbitPrefix] using first
        rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2]
    · exact ih tail

private theorem orbitPairs {f : Nat → Nat} {start k x y : Nat}
    (returned : iterateFrom f start k = start)
    (member : (x,y) ∈ cyclicPairs (orbitPrefix f start k)) : y = f x := by
  rcases cyclicPairs_cases member with pair | ⟨last,head⟩
  · exact linear_orbitPairs pair
  · cases k with
    | zero => simp [orbitPrefix] at head
    | succ k =>
      have tailVisit (s k : Nat) : (orbitPrefix f s (k+1)).getLast? = some (iterateFrom f s k) := by
        induction k generalizing s with
        | zero => rfl
        | succ k ih => exact ih (f s)
      have endEq : iterateFrom f start k = x := (Option.some.inj ((tailVisit start k).symm.trans last))
      have startEq : start = y := by simpa [orbitPrefix] using head
      rw [← endEq,← startEq,← iterateFrom_step f start k]
      exact returned.symm

private theorem one_cycle_no_empty_route (rows : List (Crossing n × Nat)) (wide : 0 < n)
    (one : cycleCount (rows.map fun row => row.1.index) = 1) {x : Nat} (inside : x < n+1) :
    strandVisits rows x ≠ [] := by
  intro empty
  let indices := rows.map fun row => row.1.index
  have fixed : follow indices x = x := followRows_of_no_visits rows x empty
  have invariant (y : Nat) : follow indices y = x ↔ y = x := by
    constructor
    · intro same
      have eq : follow indices y = follow indices x := same.trans fixed.symm
      simpa only [follow_reverse] using congrArg (follow indices.reverse) eq
    · intro same
      subst y
      exact fixed
  let y := if x = 0 then 1 else 0
  have fit : y < n+1 := by dsimp [y]; split <;> omega
  have distinct : y ≠ x := by dsimp [y]; split <;> omega
  have same := (cycleCount_one_iff indices).mp one ⟨x,inside⟩ ⟨y,fit⟩
  exact distinct ((same.invariant (p := fun v => v = x) invariant).mp rfl)

/-- A curl detected in a braid's Gauss code lies at the unique crossing
of an outer column. -/
theorem braidCode_curl_outerSingleton {b : Braid} {labels : List Nat} {code reduced : Code} {label : Nat}
    (read : braidCode b labels = some code) (curl : (Move.curl label).apply code = some reduced) :
    ∃ (front back : BraidWord b.gaps) (crossing : Crossing b.gaps),
      b.word = front ++ crossing::back ∧
      (crossing.index.val = 0 ∨ crossing.index.val+1 = b.gaps) ∧
      ∀ letter ∈ back ++ front, letter.index.val ≠ crossing.index.val := by
  obtain ⟨width,word⟩ := b
  let rows := word.zip labels
  let indices := word.map Crossing.index
  let circuit := orbitPrefix (follow indices) 0 (width+1)
  have ⟨size,distinct,knot⟩ := (braidCode_isSome_iff ⟨width,word⟩ labels).mp (by simp [read])
  have listed : rows.map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq size)
  have correctIndices : (rows.map fun row => row.1.index) = indices := by
    change rows.map (Crossing.index ∘ Prod.fst) = _
    rw [← List.map_map,listed]
  have unique : (rows.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (Nat.le_of_eq size.symm)]
    exact distinct
  have one : cycleCount indices = 1 := by
    rw [← componentCount_eq_cycleCount word]
    exact knot
  have full := (fullOrbit_iff_cycleCount_one indices).mpr one
  have covers := orbitPrefix_perm_range indices full.1
  obtain ⟨a,c,adjacent,labelA,labelC⟩ := curl_adjacent_visits curl
  have appears := (List.of_mem_zip adjacent).1
  have entries := braidCode_perm_crossingVisits read
  obtain ⟨marked,inRows,firstVisit⟩ := List.mem_flatMap.mp (entries.mem_iff.mp appears)
  have wide : 0 < width := Nat.zero_lt_of_lt marked.1.index.isLt
  have actualLabel : marked.2 = label := (crossingVisits_label marked firstVisit).symm.trans labelA
  have visits_nonempty (x : Nat) (included : x ∈ circuit) : strandVisits rows x ≠ [] := by
    apply one_cycle_no_empty_route rows wide (by rwa [correctIndices])
    exact List.mem_range.mp (covers.mem_iff.mp included)
  have split := braidCode_eq_strandVisits read
  change code = circuit.flatMap (strandVisits rows) at split
  rw [split] at adjacent
  rcases cyclicPairs_flatMap visits_nonempty adjacent with ⟨x,_,inside⟩ | ⟨x,y,next,last,first⟩
  · exact False.elim ((different_keys_of_linearPairs ((strandVisits_labels rows x).nodup unique) inside)
      (labelA.trans labelC.symm))
  · have nextCol : y = followRows rows x := by
      unfold followRows
      rw [correctIndices]
      exact orbitPairs full.2 next
    obtain ⟨front,back,decomposed⟩ := List.append_of_mem inRows
    change rows = front ++ marked :: back at decomposed
    have noOther : marked.2 ∉ front.map Prod.snd ∧ marked.2 ∉ back.map Prod.snd := by
      rw [decomposed,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at unique
      exact ⟨fun yes => unique.2.2 _ yes _ List.mem_cons_self rfl,unique.2.1.1⟩
    have headAt := first_visit_touches_column front back marked y c (labelC.trans actualLabel.symm)
      noOther.1 noOther.2 (by simpa only [decomposed] using first)
    have tailAt := after_last_visit_untouched (front ++ [marked]) back x a
      (labelA ▸ actualLabel ▸ noOther.2) (by simpa only [decomposed,List.append_assoc,List.singleton_append] using last)
    have tailAt' : ∀ row ∈ back, ¬ touchesColumn row.1 y := by
      rw [List.append_assoc,List.singleton_append,← decomposed,← nextCol] at tailAt
      exact tailAt
    have avoid : ∀ letter ∈ back.map Prod.fst ++ front.map Prod.fst, ¬ touchesColumn letter y := by
      intro letter mem
      rcases List.mem_append.mp mem with late | early
      · obtain ⟨row,member,rfl⟩ := List.mem_map.mp late
        exact tailAt' row member
      · obtain ⟨row,member,rfl⟩ := List.mem_map.mp early
        exact headAt.2 row member
    have wordEq : word = front.map Prod.fst ++ marked.1 :: back.map Prod.fst := by
      rw [← listed,decomposed,List.map_append,List.map_cons]
    have onlyGap (i : Fin width) (touches : y = i.val ∨ y = i.val+1) : i = marked.1.index := by
      obtain ⟨letter,member,index⟩ := List.mem_map.mp (GeneratorRepetition.generator_mem_of_isKnot ⟨width,word⟩ knot i)
      have incident : touchesColumn letter y := by simpa [touchesColumn,index] using touches
      rw [wordEq] at member
      rcases List.mem_append.mp member with early | afterFront
      · exact False.elim (avoid letter (List.mem_append_right _ early) incident)
      · rcases List.mem_cons.mp afterFront with rfl | late
        · exact index.symm
        · exact False.elim (avoid letter (List.mem_append_left _ late) incident)
    have touch := headAt.1
    have within : marked.1.index.val < width := marked.1.index.isLt
    simp only [touchesColumn] at touch
    have outer : y = 0 ∨ y = width := by
      apply Classical.byContradiction
      intro inner
      have positive : 0 < y := by omega
      have below : y < width := by omega
      let before : Fin width := ⟨y-1,by omega⟩
      let after : Fin width := ⟨y,below⟩
      have same := (onlyGap before (Or.inr (by dsimp [before]; omega))).trans
        (onlyGap after (.inl rfl)).symm
      have eq := congrArg Fin.val same
      change y-1 = y at eq
      omega
    refine ⟨_,_,marked.1,wordEq,?_,?_⟩
    · change marked.1.index.val = 0 ∨ marked.1.index.val+1 = width
      omega
    · intro letter member same
      exact avoid letter member (by simpa [touchesColumn,same] using touch)

/-- A curl of a one-component braid closure gives a Markov equivalence
that removes one strand and crossing. -/
theorem braidCode_curl_markov_reduce {b : Braid} {labels : List Nat} {code reduced : Code} {label : Nat}
    (read : braidCode b labels = some code) (curl : (Move.curl label).apply code = some reduced) :
    ∃ smaller : Braid, smaller.gaps+1 = b.gaps ∧ smaller.word.length+1 = b.word.length ∧
      MarkovEquivalent b smaller := by
  obtain ⟨gaps,word⟩ := b
  obtain ⟨front,back,crossing,wordEq,_,unique⟩ := braidCode_curl_outerSingleton read curl
  change word = front ++ crossing::back at wordEq
  change ∃ smaller : Braid, smaller.gaps+1 = gaps ∧ smaller.word.length+1 = word.length ∧
    MarkovEquivalent ⟨gaps,word⟩ smaller
  rw [wordEq]
  exact SingletonCut.collapse_singleton _ _ crossing unique

/-- A checked curl deletion together with its smaller braid realization. -/
structure BraidCurlLift (source : Braid) (labels : List Nat) (label : Nat) where
  target : Braid
  targetLabels : List Nat
  markov : MarkovEquivalent source target
  width : target.gaps+1 = source.gaps
  length : target.word.length+1 = source.word.length
  sourceCode : Code
  deletedCode : Code
  targetCode : Code
  sourceRead : braidCode source labels = some sourceCode
  deletion : (Move.curl label).apply sourceCode = some deletedCode
  targetRead : braidCode target targetLabels = some targetCode
  matched : cyclicLabelMatch deletedCode targetCode = true

/-- Locate the crossing, try either end destabilization, and check the
resulting closure code against the planar deletion. -/
def replayBraidCurl (source : Braid) (labels : List Nat) (label : Nat) : Option (BraidCurlLift source labels label) := do
  let start ← (braidCode source labels).attach
  let deleted ← ((Move.curl label).apply start.val).attach
  let cut ← labels.idxOf? label
  let kept := labels.drop (cut+1) ++ labels.take cut
  [false,true].findSome? fun atLeft => do
    let target ← BraidMarkovReplay.applyEdit source (.trim cut atLeft)
    let stop ← (braidCode target.val kept).attach
    if check : target.val.gaps+1 = source.gaps ∧ target.val.word.length+1 = source.word.length ∧
        cyclicLabelMatch deleted.val stop.val = true then
      some ⟨target.val,kept,target.property,check.1,check.2.1,start.val,deleted.val,stop.val,
        start.property,deleted.property,stop.property,check.2.2⟩
    else none

end Jones.GaussReidemeister
