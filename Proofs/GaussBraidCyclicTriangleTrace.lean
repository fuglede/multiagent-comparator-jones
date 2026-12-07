import Proofs.GaussBraidCyclicTriangle
import Proofs.TemperleyLiebLoopJones

/-! A cyclic Gauss triangle gives an exact Jones coefficient formula in
terms of the three intervening words and a narrower closure trace. -/

namespace Jones.GaussReidemeister

open TemperleyLiebLoop (outerTripleBraidWord outerTripleJones)

private theorem exists_narrow (word : BraidWord (n+1))
    (bounds : ∀ c ∈ word, c.index.val < n) :
    ∃ narrow : BraidWord n, narrow.map Crossing.widen = word := by
  obtain ⟨narrow,eq⟩ := SingletonCut.exists_unlift 0 n (by omega : 0+n ≤ n+1) word
    (fun c h => ⟨Nat.zero_le _,by simpa using bounds c h⟩)
  have liftEq : SingletonCut.liftCrossing 0 (by omega : 0+n ≤ n+1) = @Crossing.widen n := by
    funext c
    simp only [SingletonCut.liftCrossing,ResolutionColumnInterval.liftRow,Crossing.widen,Crossing.mk.injEq,and_true]
    exact Fin.ext (Nat.add_zero _)
  exact ⟨narrow,liftEq ▸ eq⟩

private def markedWord (i : Fin n) (s t u : Sign) (a b c : BraidWord n) : BraidWord n :=
  ⟨i,s⟩::(a ++ ⟨i,t⟩::(b ++ ⟨i,u⟩::c))

private theorem right_outer_formula (s t u : Sign) (a b c : BraidWord (n+1))
    (away : ∀ letter ∈ a ++ b ++ c, letter.index.val < n) :
    ∃ x y z : BraidWord n,
      jonesCoefficient ⟨n+1,markedWord (Fin.last n) s t u a b c⟩ = outerTripleJones x y z s t u := by
  obtain ⟨x,eqA⟩ := exists_narrow a (fun letter h => away letter (by simp [h]))
  obtain ⟨y,eqB⟩ := exists_narrow b (fun letter h => away letter (by simp [h]))
  obtain ⟨z,eqC⟩ := exists_narrow c (fun letter h => away letter (by simp [h]))
  exact ⟨x,y,z,by simpa only [outerTripleBraidWord,markedWord,eqA,eqB,eqC] using
    TemperleyLiebLoop.jonesCoefficient_outerTriple x y z s t u⟩

private theorem outer_formula (i : Fin (n+1)) (s t u : Sign) (a b c : BraidWord (n+1))
    (outer : i.val = 0 ∨ i.val+1 = n+1)
    (away : ∀ letter ∈ a ++ b ++ c, letter.index ≠ i) :
    ∃ x y z : BraidWord n, jonesCoefficient ⟨n+1,markedWord i s t u a b c⟩ = outerTripleJones x y z s t u := by
  rcases outer with first | last
  · let refl := @HorizontalReflection.reflectCrossing (n+1)
    have edge : i.rev = Fin.last n := Fin.ext (by simp [Fin.val_rev,first])
    have rest : ∀ letter ∈ a.map refl ++ b.map refl ++ c.map refl, letter.index.val < n := by
      intro letter mem
      rw [← List.map_append,← List.map_append] at mem
      obtain ⟨original,inRows,rfl⟩ := List.mem_map.mp mem
      have positive : 0 < original.index.val := by
        have different : original.index.val ≠ 0 := fun eq => away original inRows (Fin.ext (eq.trans first.symm))
        omega
      change original.index.rev.val < n
      simp only [Fin.val_rev]
      omega
    obtain ⟨x,y,z,eq⟩ := right_outer_formula s t u (a.map refl) (b.map refl) (c.map refl) rest
    have reflection := HorizontalReflection.jonesCoefficient_reflect (markedWord i s t u a b c)
    have eqWord : (markedWord i s t u a b c).map refl =
        markedWord (Fin.last n) s t u (a.map refl) (b.map refl) (c.map refl) := by
      simp only [markedWord,refl,List.map_cons,List.map_append,HorizontalReflection.reflectCrossing,edge]
    exact ⟨x,y,z,(by simpa only [← eqWord] using reflection.symm :
      jonesCoefficient ⟨n+1,markedWord i s t u a b c⟩ =
        jonesCoefficient ⟨n+1,markedWord (Fin.last n) s t u (a.map refl) (b.map refl) (c.map refl)⟩).trans eq⟩
  · have edge : i = Fin.last n := Fin.ext (by exact Nat.add_right_cancel last)
    subst i
    apply right_outer_formula
    intro letter mem
    have fit := letter.index.isLt
    have different : letter.index.val ≠ n := fun same => away letter mem (Fin.ext same)
    omega

/-- The outer-triple structure gives all Jones coefficients from an
exact state sum on the narrower braid, with possibly mixed signs. -/
theorem OuterTriangle.jones_eq_narrow_trace {source : Braid} {labels : List Nat} {a b c : Nat}
    (triangle : OuterTriangle source labels a b c) (size : source.word.length = labels.length) :
    ∃ (n : Nat) (x y z : BraidWord n) (s t u : Sign), source.gaps = n+1 ∧ s ≠ t ∧
      jonesCoefficient source = outerTripleJones x y z s t u := by
  obtain ⟨gaps,word⟩ := source
  cases gaps with
  | zero => exact Fin.elim0 triangle.first.1.index
  | succ n =>
    have listed : (word.zip labels).map Prod.fst = word := List.map_fst_zip (Nat.le_of_eq size)
    let i := triangle.first.1.index
    let s := triangle.first.1.sign
    let t := triangle.second.1.sign
    let u := triangle.third.1.sign
    let x := triangle.left.map Prod.fst
    let y := triangle.middle.map Prod.fst
    let z := triangle.right.map Prod.fst
    have sameB : (⟨i,t⟩ : Crossing (n+1)) = triangle.second.1 := by
      change (⟨triangle.first.1.index,triangle.second.1.sign⟩ : Crossing (n+1)) = triangle.second.1
      rw [triangle.sameSecond]
    have sameC : (⟨i,u⟩ : Crossing (n+1)) = triangle.third.1 := by
      change (⟨triangle.first.1.index,triangle.third.1.sign⟩ : Crossing (n+1)) = triangle.third.1
      rw [triangle.sameThird]
    have moved := jonesCoefficient_cycle (triangle.cutFront.map Prod.fst) (triangle.cutBack.map Prod.fst)
    have forward : jonesCoefficient ⟨n+1,word⟩ = jonesCoefficient ⟨n+1,markedWord i s t u x y z⟩ := by
      have cut := triangle.beforeCut
      change word.zip labels = _ at cut
      rw [← List.map_append,← List.map_append,← cut,listed,triangle.afterCut] at moved
      simpa only [markedWord,List.map_cons,List.map_append,sameB,sameC,i,s,t,u,x,y,z] using moved
    have exclusive : ∀ letter ∈ x ++ y ++ z, letter.index ≠ i := by
      intro letter inRest
      change letter ∈ triangle.left.map Prod.fst ++ triangle.middle.map Prod.fst ++
        triangle.right.map Prod.fst at inRest
      rw [← List.map_append,← List.map_append] at inRest
      obtain ⟨row,inRows,rfl⟩ := List.mem_map.mp inRest
      exact triangle.onlyMarked row inRows
    have atEnd : i.val = 0 ∨ i.val+1 = n+1 := triangle.outer
    obtain ⟨a',b',c',formula⟩ := outer_formula i s t u x y z atEnd exclusive
    exact ⟨n,a',b',c',s,t,u,rfl,triangle.opposite,forward.trans formula⟩

end Jones.GaussReidemeister
