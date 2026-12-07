import Proofs.GaussBraidStrand
import Proofs.SingletonWidthReduction
import Proofs.GaussBraidMoveReplay

/-! A curl of a one-component braid closure exposes a singleton
generator and therefore a width-changing Markov move. -/

namespace Jones.GaussReidemeister

open ClosurePermutation CyclicAdjacency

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
  have ⟨size,distinct,knot⟩ := (braidCode_isSome_iff ⟨width,word⟩ labels).mp (by simp [read])
  have listed : rows.map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq size)
  have unique : (rows.map Prod.snd).Nodup := by
    rw [List.map_snd_zip (Nat.le_of_eq size.symm)]
    exact distinct
  obtain ⟨a,c,adjacent,labelA,labelC⟩ := curl_adjacent_visits curl
  have appears := (List.of_mem_zip adjacent).1
  have entries := braidCode_perm_crossingVisits read
  obtain ⟨marked,inRows,firstVisit⟩ := List.mem_flatMap.mp (entries.mem_iff.mp appears)
  have wide : 0 < width := Nat.zero_lt_of_lt marked.1.index.isLt
  have actualLabel : marked.2 = label := (crossingVisits_label marked firstVisit).symm.trans labelA
  have split := braidCode_adjacent_cases read wide adjacent
  rcases split with ⟨x,inside⟩ | ⟨x,last,first⟩
  · exact False.elim ((different_keys_of_linearPairs ((strandVisits_labels rows x).nodup unique) inside)
      (labelA.trans labelC.symm))
  · let y := followRows rows x
    change (strandVisits rows y).head? = some c at first
    change (strandVisits rows x).getLast? = some a at last
    obtain ⟨front,back,decomposed⟩ := List.append_of_mem inRows
    change rows = front ++ marked :: back at decomposed
    have noOther := marked_label_outside front back marked (decomposed ▸ unique)
    have headAt := first_visit_touches_column front back marked y c (labelC.trans actualLabel.symm)
      noOther.1 noOther.2 (by simpa only [y,decomposed] using first)
    have tailAt := after_last_visit_untouched (front ++ [marked]) back x a
      (labelA ▸ actualLabel ▸ noOther.2) (by simpa only [decomposed,List.append_assoc,List.singleton_append] using last)
    have tailAt' : ∀ row ∈ back, ¬ touchesColumn row.1 y := by
      rwa [List.append_assoc,List.singleton_append,← decomposed] at tailAt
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
    let lift ← BraidDiagramLift.checkEndpoint 1 1 start deleted kept target
    return ⟨lift.target,lift.targetLabels,lift.markov,lift.width,lift.length,lift.sourceCode,lift.editedCode,
      lift.targetCode,lift.sourceRead,lift.changed,lift.targetRead,lift.matched⟩

end Jones.GaussReidemeister
