import Proofs.GaussBraidBigon
import Proofs.BraidOuterPairReduction

/-! A checked antiparallel bigon imposes a minimum multiplicity on the
neighboring generator in a braid representative of minimum width. -/

namespace Jones.GaussReidemeister

/-- An antiparallel bigon in a minimum-width knot braid has at least two
crossings on the neighboring generator in each cyclic interval. -/
theorem braidCode_antiparallel_bigon_neighbor_counts_of_minimal
    {source : Braid} {labels : List Nat} {code edited : Code} {c d : Nat}
    (read : braidCode source labels = some code) (bigon : (Move.bigon c d).apply code = some edited)
    (antiparallel : bigonSameDirection code c d = false)
    (minimal : ∀ target : Braid, MarkovEquivalent source target → source.gaps ≤ target.gaps) :
    ∃ (front middle back : List (Crossing source.gaps × Nat)) (left right : Crossing source.gaps × Nat)
      (neighbor : Fin source.gaps),
      source.word.zip labels = front ++ left::(middle ++ right::back) ∧
      ((left.2 = c ∧ right.2 = d) ∨ (left.2 = d ∧ right.2 = c)) ∧
      (neighbor.val+1 = left.1.index.val ∨ left.1.index.val+1 = neighbor.val) ∧
      2 ≤ (middle.map fun row => row.1.index).count neighbor ∧
      2 ≤ ((back ++ front).map fun row => row.1.index).count neighbor := by
  obtain ⟨width,word⟩ := source
  obtain ⟨front,middle,back,left,right,split,marked,same,flipped,outer,unique⟩ :=
    braidCode_antiparallel_bigon_outerPair read bigon antiparallel
  have ⟨length,_,knot⟩ := (braidCode_isSome_iff ⟨width,word⟩ labels).mp (by simp [read])
  have listed : (word.zip labels).map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq length)
  let edge := left.1.index
  let s := left.1.sign
  have crossingRight : (⟨edge,s.flip⟩ : Crossing width) = right.1 := by
    change (⟨left.1.index,left.1.sign.flip⟩ : Crossing width) = right.1
    rw [same,← flipped]
  have wordEq : word = front.map Prod.fst ++ ⟨edge,s⟩ :: (middle.map Prod.fst ++ ⟨edge,s.flip⟩ :: back.map Prod.fst) := by
    rw [crossingRight,← listed,split,List.map_append,List.map_cons,List.map_append,List.map_cons]
  have noOther : ∀ letter ∈ front.map Prod.fst ++ middle.map Prod.fst ++ back.map Prod.fst, letter.index ≠ edge := by
    intro letter member
    rw [← List.map_append,← List.map_append] at member
    obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp member
    exact unique row inRows
  change IsKnot ⟨width,word⟩ at knot
  rw [wordEq] at knot
  have wide : 2 ≤ width := BraidOuterPairReduction.gaps_ge_two (front.map Prod.fst) (middle.map Prod.fst)
    (back.map Prod.fst) edge s noOther knot
  have neighborExists : ∃ neighbor : Fin width, neighbor.val+1 = edge.val ∨ edge.val+1 = neighbor.val := by
    have atEnd : edge.val = 0 ∨ edge.val+1 = width := outer
    rcases atEnd with first | last
    · exact ⟨⟨1,by omega⟩,.inr (by simp only [first,Nat.zero_add])⟩
    · exact ⟨⟨edge.val-1,by omega⟩,.inl (by change edge.val-1+1 = edge.val; omega)⟩
  obtain ⟨neighbor,adjacent⟩ := neighborExists
  have bounds := BraidOuterPairReduction.neighbor_counts_of_minimal (front.map Prod.fst)
    (middle.map Prod.fst) (back.map Prod.fst) edge neighbor s outer adjacent noOther knot (by
      intro target move
      apply minimal target
      rwa [wordEq])
  refine ⟨front,middle,back,left,right,neighbor,split,marked,adjacent,?_⟩
  simpa only [List.map_append,List.map_map,Function.comp_def] using bounds

/-- The extra uses of the neighboring generator give a crossing-count
lower bound for a minimum-width knot braid with an antiparallel bigon. -/
theorem braidCode_antiparallel_bigon_length_of_minimal
    {source : Braid} {labels : List Nat} {code edited : Code} {c d : Nat}
    (read : braidCode source labels = some code) (bigon : (Move.bigon c d).apply code = some edited)
    (antiparallel : bigonSameDirection code c d = false)
    (minimal : ∀ target : Braid, MarkovEquivalent source target → source.gaps ≤ target.gaps) :
    2*source.gaps+2+source.gaps%2 ≤ source.word.length := by
  obtain ⟨front,middle,back,left,right,neighbor,split,_,_,inside,outside⟩ :=
    braidCode_antiparallel_bigon_neighbor_counts_of_minimal read bigon antiparallel minimal
  have ⟨size,_,knot⟩ := (braidCode_isSome_iff source labels).mp (by simp [read])
  have listed : (source.word.zip labels).map Prod.fst = source.word := List.map_fst_zip (Nat.le_of_eq size)
  have uses : 4 ≤ (source.word.map Crossing.index).count neighbor := by
    rw [← listed,split,List.map_map]
    simp only [List.map_append,List.map_cons,List.count_append,List.count_cons,Function.comp_def] at outside ⊢
    omega
  have ⟨residual,length,counts⟩ := GeneratorRepetition.extra_indices_after_two source knot
    (SingletonCut.no_singletons_of_minimal_width source minimal)
  rw [counts neighbor] at uses
  have fit := List.count_le_length (a := neighbor) (l := residual)
  have parity := ClosurePermutation.word_length_parity_of_isKnot source knot
  omega

/-- Try the width reduction at the two crossings of a checked antiparallel bigon. -/
def replayBraidAntiparallelBigonTrim (source : Braid) (labels : List Nat) (c d : Nat) :
    Option (BraidOuterPairReduction.Trimmed source) := do
  let code ← braidCode source labels
  let _ ← (Move.bigon c d).apply code
  if bigonSameDirection code c d then none
  else
    let i ← labels.idxOf? c
    let j ← labels.idxOf? d
    BraidOuterPairReduction.trimAt source i j

end Jones.GaussReidemeister
