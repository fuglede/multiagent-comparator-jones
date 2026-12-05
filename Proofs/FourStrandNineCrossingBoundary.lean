import Proofs.BoundaryDoubleReduction

/-!
# A nine-crossing four-strand case with a mixed doubled boundary
-/

namespace Jones.FourStrandNineCrossing

open BoundaryDouble ClosurePermutation

private def boundaryPair (i k : Fin 3) : Prop :=
  (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0)

private theorem only_middle_neighbor (i k : Fin 3) (ends : boundaryPair i k) :
    (i.val+1 = (1 : Fin 3).val ∨ (1 : Fin 3).val+1 = i.val) ∧
      ∀ a : Fin 3, i.val+1 = a.val ∨ a.val+1 = i.val → a = 1 := by
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    refine ⟨by decide, fun a h => Fin.ext ?_⟩
    have bound := a.isLt
    rcases h with h | h <;> change _ = 1 <;> simp only [Fin.val_zero, Fin.val_two] at h <;> omega

private def arcIndices (k : Fin 3) : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => (arcIndices k n).flatMap fun w => [1 :: w,k :: w]

private theorem mem_arcIndices (k : Fin 3) (w : List (Fin 3))
    (indices : ∀ a ∈ w, a = 1 ∨ a = k) : w ∈ arcIndices k w.length := by
  induction w with
  | nil => simp [arcIndices]
  | cons a w ih =>
    have member := ih (fun b hb => indices b (List.mem_cons_of_mem _ hb))
    exact List.mem_flatMap.mpr ⟨w,member,by simpa using indices a (by simp)⟩

private def shortArcs (k : Fin 3) (endpoint bound : Nat) : List (List (Fin 3)) :=
  ((List.range (bound+1)).flatMap (arcIndices k)).filter fun w =>
    decide (w.count 1 = 2 ∧ follow w endpoint ≠ endpoint)

private theorem shortArcs_mem (k : Fin 3) (endpoint bound : Nat) (w : List (Fin 3))
    (len : w.length ≤ bound) (indices : ∀ a ∈ w, a = 1 ∨ a = k)
    (two : w.count 1 = 2) (moves : follow w endpoint ≠ endpoint) :
    w ∈ shortArcs k endpoint bound :=
  List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (by omega),mem_arcIndices k w indices⟩,
      decide_eq_true ⟨two,moves⟩⟩

private def innerEndpoint (i : Fin 3) : Nat := if i = 0 then 1 else 2

private theorem shortArcs_eq (i k : Fin 3) (ends : boundaryPair i k) :
    shortArcs k (innerEndpoint i) 2 = [] ∧
    shortArcs k (innerEndpoint i) 4 = [[1,k,1],[k,1,k,1],[1,k,1,k]] := by
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

private theorem classify_arc (i k : Fin 3) (ends : boundaryPair i k) (w : List (Fin 3))
    (missing : i ∉ w) (two : w.count 1 = 2)
    (move : follow w (innerEndpoint i) ≠ innerEndpoint i) :
    3 ≤ w.length ∧ (w.length ≤ 4 → w ∈ [[1,k,1],[k,1,k,1],[1,k,1,k]]) := by
  have indices : ∀ a ∈ w, a = 1 ∨ a = k := by
    intro a ha
    have different : a ≠ i := fun h => missing (h ▸ ha)
    have bound := a.isLt
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h : a.val ≠ 0 := fun h => different (Fin.ext h)
      by_cases one : a.val = 1
      · exact .inl (Fin.ext one)
      · exact .inr (Fin.ext (by change a.val = 2; omega))
    · have h : a.val ≠ 2 := fun h => different (Fin.ext h)
      by_cases one : a.val = 1
      · exact .inl (Fin.ext one)
      · exact .inr (Fin.ext (by change a.val = 0; omega))
  obtain ⟨small,full⟩ := shortArcs_eq i k ends
  constructor
  · by_cases length : 3 ≤ w.length
    · exact length
    · have member := shortArcs_mem k (innerEndpoint i) 2 w (by omega) indices two move
      rw [small] at member
      exact False.elim (List.not_mem_nil member)
  · intro length
    exact full ▸ shortArcs_mem k (innerEndpoint i) 4 w length indices two move

private theorem moves_inner_endpoint (i k : Fin 3) (ends : boundaryPair i k)
    (s t : Sign) (u v : BraidWord 3) (missing : ∀ c ∈ u ++ v, c.index ≠ i)
    (knot : IsKnot ⟨3,⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v⟩) :
    ∀ w ∈ [u,v], follow (w.map Crossing.index) (innerEndpoint i) ≠ innerEndpoint i := by
  have absent (w : BraidWord 3) (inside : w ⊆ u ++ v) : i ∉ w.map Crossing.index := by
    intro member
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp member
    exact missing c (inside hc) eq
  have cycle := (componentCount_eq_cycleCount (⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v)).symm.trans knot
  obtain ⟨left,right⟩ := GeneratorRepetition.double_boundary_arcs_move_inner_endpoint i
    (u.map Crossing.index) (v.map Crossing.index)
    (absent u (List.subset_append_left ..)) (absent v (List.subset_append_right ..)) (by
      simpa only [List.map_cons, List.map_append] using cycle)
  intro w member
  have mapMem : w.map Crossing.index ∈ [u.map Crossing.index,v.map Crossing.index] :=
    List.mem_map_of_mem member
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact left rfl _ mapMem
  · exact right rfl _ mapMem

/-- The two middle-generator pairs surround crossings at the opposite
boundary. Its third crossing is placed last. -/
def mixedBoundaryWord (i k : Fin 3) (s a b c d e f g : Sign) : BraidWord 3 :=
  [⟨i,s⟩,⟨1,a⟩,⟨k,b⟩,⟨1,c⟩,⟨i,s.flip⟩,⟨1,d⟩,⟨k,e⟩,⟨1,f⟩,⟨k,g⟩]

private theorem lift_three (i j k : Fin 3) (w : BraidWord 3)
    (shape : w.map Crossing.index = [i,j,k]) :
    ∃ a b c : Sign, w = [⟨i,a⟩,⟨j,b⟩,⟨k,c⟩] := by
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at shape
  obtain ⟨⟨_,a⟩,_,rfl,rfl,⟨⟨_,b⟩,_,rfl,rfl,⟨⟨_,c⟩,_,rfl,rfl,rfl⟩⟩⟩ := shape
  exact ⟨a,b,c,rfl⟩

private theorem lift_four (i j k l : Fin 3) (w : BraidWord 3)
    (shape : w.map Crossing.index = [i,j,k,l]) :
    ∃ a b c d : Sign, w = [⟨i,a⟩,⟨j,b⟩,⟨k,c⟩,⟨l,d⟩] := by
  obtain ⟨⟨_,a⟩,tail,rfl,rfl,mapped⟩ := List.map_eq_cons_iff.mp shape
  obtain ⟨b,c,d,rfl⟩ := lift_three j k l tail mapped
  exact ⟨a,b,c,d,rfl⟩

private theorem rotate_boundary (i : Fin 3) (s : Sign) (u v : BraidWord 3) :
    MarkovEquivalent ⟨3,⟨i,s⟩ :: u ++ ⟨i,s.flip⟩ :: v⟩
      ⟨3,⟨i,s.flip⟩ :: v ++ ⟨i,s⟩ :: u⟩ := by
  simpa only [List.cons_append, List.append_assoc] using
    (MarkovEquivalent.step (.cycle (⟨i,s⟩ :: u) (⟨i,s.flip⟩ :: v)))

private theorem normalize_short_first (i k : Fin 3) (ends : boundaryPair i k)
    (s : Sign) (u v : BraidWord 3) (short : u.map Crossing.index = [1,k,1])
    (long : v.map Crossing.index = [k,1,k,1] ∨ v.map Crossing.index = [1,k,1,k]) :
    ∃ first a b c d e f g : Sign,
      MarkovEquivalent ⟨3,⟨i,s⟩ :: u ++ ⟨i,s.flip⟩ :: v⟩
        ⟨3,mixedBoundaryWord i k first a b c d e f g⟩ := by
  obtain ⟨a,b,c,rfl⟩ := lift_three 1 k 1 u short
  rcases long with before | after
  · obtain ⟨g,d,e,f,rfl⟩ := lift_four k 1 k 1 v before
    have apart : i.val+1 < k.val ∨ k.val+1 < i.val := by
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    have commute := ((SignedArtin.commute_signed i k s.flip g apart).context
      [⟨i,s⟩,⟨1,a⟩,⟨k,b⟩,⟨1,c⟩] [⟨1,d⟩,⟨k,e⟩,⟨1,f⟩]).markov
    have cycle := rotate_boundary i s [⟨1,a⟩,⟨k,b⟩,⟨1,c⟩,⟨k,g⟩] [⟨1,d⟩,⟨k,e⟩,⟨1,f⟩]
    have flip_twice : s.flip.flip = s := by cases s <;> rfl
    exact ⟨s.flip,d,e,f,a,b,c,g,by
      simpa only [mixedBoundaryWord, flip_twice, List.cons_append, List.nil_append] using
        commute.trans cycle⟩
  · obtain ⟨d,e,f,g,rfl⟩ := lift_four 1 k 1 k v after
    exact ⟨s,a,b,c,d,e,f,g,.refl _⟩

/-- Every nine-crossing four-strand knot with a mixed doubled boundary
and at most four middle crossings admits a width reduction or has the
displayed cyclic order. -/
theorem mixed_boundary_normal_form (w : BraidWord 3) (i k : Fin 3)
    (ends : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0))
    (knot : IsKnot ⟨3,w⟩) (len : w.length = 9)
    (twice : (w.map Crossing.index).count i = 2)
    (middle : (w.map Crossing.index).count 1 ≤ 4)
    (mixed : ¬ ∃ s : Sign, ∀ c ∈ w, c.index = i → c.sign = s) :
    (∃ small : Braid, small.gaps+1 = 3 ∧ small.word.length+1 = w.length ∧
      MarkovEquivalent ⟨3,w⟩ small) ∨
    ∃ s a b c d e f g : Sign, MarkovEquivalent ⟨3,w⟩ ⟨3,mixedBoundaryWord i k s a b c d e f g⟩ := by
  by_cases reduction : ∃ small : Braid, small.gaps+1 = 3 ∧
      small.word.length+1 = w.length ∧ MarkovEquivalent ⟨3,w⟩ small
  · exact .inl reduction
  obtain ⟨adjacent,only⟩ := only_middle_neighbor i k ends
  obtain ⟨s,u,v,perm,rotate,noI,total,twoU,twoV⟩ :=
    arcs_of_mixed_double_boundary ⟨3,w⟩ knot i 1 adjacent only twice mixed reduction
  have size := perm.length_eq
  change w.length = (⟨i,s⟩ :: u ++ ⟨i,s.flip⟩ :: v).length at size
  simp only [len, List.length_append, List.length_cons] at size
  have noIndex (arc : BraidWord 3) (inside : arc ⊆ u ++ v) :
      i ∉ arc.map Crossing.index := by
    intro appears
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp appears
    exact noI c (inside hc) eq
  have move := moves_inner_endpoint i k ends s s.flip u v noI
    (SingletonCut.isKnot_of_markov rotate knot)
  change (u.map Crossing.index).count 1 + (v.map Crossing.index).count 1 =
    (w.map Crossing.index).count 1 at total
  obtain ⟨uBound,uForm⟩ := classify_arc i k ends (u.map Crossing.index)
    (noIndex u (List.subset_append_left ..)) (by omega) (move u (by simp))
  obtain ⟨vBound,vForm⟩ := classify_arc i k ends (v.map Crossing.index)
    (noIndex v (List.subset_append_right ..)) (by omega) (move v (by simp))
  simp only [List.length_map] at uBound vBound uForm vForm
  have shapes (a b : BraidWord 3)
      (aForm : a.map Crossing.index ∈ [[1,k,1],[k,1,k,1],[1,k,1,k]])
      (bForm : b.map Crossing.index ∈ [[1,k,1],[k,1,k,1],[1,k,1,k]])
      (aSize : a.length = 3) (bSize : b.length = 4) :
      a.map Crossing.index = [1,k,1] ∧
      (b.map Crossing.index = [k,1,k,1] ∨ b.map Crossing.index = [1,k,1,k]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at aForm bForm
    constructor
    · rcases aForm with h | h | h
      · exact h
      · have bad := congrArg List.length h
        simp [aSize] at bad
      · have bad := congrArg List.length h
        simp [aSize] at bad
    · rcases bForm with h | h
      · have bad := congrArg List.length h
        simp [bSize] at bad
      · exact h
  have uCover := uForm (by omega)
  have vCover := vForm (by omega)
  by_cases shorter : u.length = 3
  · obtain ⟨a,b⟩ := shapes u v uCover vCover shorter (by omega)
    obtain ⟨first,a,b,c,d,e,f,g,move⟩ := normalize_short_first i k ends s u v a b
    exact .inr ⟨first,a,b,c,d,e,f,g,rotate.trans move⟩
  · obtain ⟨a,b⟩ := shapes v u vCover uCover (by omega) (by omega)
    obtain ⟨first,a,b,c,d,e,f,g,move⟩ := normalize_short_first i k ends s.flip v u a b
    have flip_twice : s.flip.flip = s := by cases s <;> rfl
    exact .inr ⟨first,a,b,c,d,e,f,g,rotate.trans ((rotate_boundary i s u v).trans
      (by simpa only [flip_twice] using move))⟩

private theorem signs_of_middle_block (i k : Fin 3) (ends : boundaryPair i k)
    (front back : BraidWord 3) (a b c : Sign)
    (twice : ((front ++ back).map Crossing.index).count i = 2)
    (middle : ((front ++ back).map Crossing.index).count 1 = 2)
    (mixed : ¬ ∃ s : Sign, ∀ x ∈ front ++ back, x.index = i → x.sign = s)
    (knot : IsKnot ⟨3,front ++ [⟨1,a⟩,⟨k,b⟩,⟨1,c⟩] ++ back⟩)
    (noReduction : ¬ ∃ small : Braid, small.gaps+1 = 3 ∧
      small.word.length+1 = (front ++ ([⟨1,a⟩,⟨k,b⟩,⟨1,c⟩] : BraidWord 3) ++ back).length ∧
      MarkovEquivalent ⟨3,front ++ [⟨1,a⟩,⟨k,b⟩,⟨1,c⟩] ++ back⟩ small) :
    c = a ∧ b = a.flip := by
  have near : (1 : Fin 3).val+1 = k.val ∨ k.val+1 = (1 : Fin 3).val := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have different : (1 : Fin 3) ≠ i ∧ k ≠ i ∧ k ≠ 1 := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have incompatible : ¬ (a = b ∨ c = b) := by
    intro shares
    have slide : SignedArtin.Equivalent [⟨1,a⟩,⟨k,b⟩,⟨1,c⟩] [⟨k,c⟩,⟨1,b⟩,⟨k,a⟩] := by
      rcases shares with rfl | rfl
      · exact SignedArtin.braid_signed_right 1 k a c near
      · exact (SignedArtin.braid_signed_right k 1 c a near.symm).symm
    let changed : BraidWord 3 := front ++ [⟨k,c⟩,⟨1,b⟩,⟨k,a⟩] ++ back
    have equivalent := (slide.context front back).markov
    have changedKnot : IsKnot ⟨3,changed⟩ := SingletonCut.isKnot_of_markov equivalent knot
    have changedTwice : (changed.map Crossing.index).count i = 2 := by
      simpa [changed, different.1, different.2.1, List.count_append, Nat.add_assoc] using twice
    have changedMiddle : (changed.map Crossing.index).count 1 ≤ 3 := by
      simp [changed, different.2.2, List.count_append]
      simp only [List.map_append, List.count_append] at middle
      omega
    have changedMixed : ¬ ∃ s : Sign, ∀ x ∈ changed, x.index = i → x.sign = s := by
      rintro ⟨s,sign⟩
      apply mixed
      refine ⟨s,fun x member pos => sign x ?_ pos⟩
      rcases List.mem_append.mp member with before | after
      · exact List.mem_append_left _ (List.mem_append_left _ before)
      · exact List.mem_append_right _ after
    obtain ⟨adjacent,only⟩ := only_middle_neighbor i k ends
    have noChangedReduction : ¬ ∃ small : Braid, small.gaps+1 = 3 ∧
        small.word.length+1 = changed.length ∧ MarkovEquivalent ⟨3,changed⟩ small := by
      rintro ⟨small,gaps,size,reduce⟩
      exact noReduction ⟨small,gaps,by simpa [changed] using size,equivalent.trans reduce⟩
    obtain ⟨s,u,v,_,_,_,total,atLeastU,atLeastV⟩ :=
      arcs_of_mixed_double_boundary ⟨3,changed⟩ changedKnot i 1 adjacent only
        changedTwice changedMixed noChangedReduction
    change (u.map Crossing.index).count 1 + (v.map Crossing.index).count 1 =
      (changed.map Crossing.index).count 1 at total
    omega
  cases a <;> cases b <;> cases c <;> simp_all [Sign.flip]

/-- The residual words have two homogeneous middle-generator pairs, each
opposite in sign to the crossing they surround. -/
def mixedBoundaryProfile (i k : Fin 3) (s p q extra : Sign) : BraidWord 3 :=
  mixedBoundaryWord i k s p p.flip p q q.flip q extra

/-- At most sixteen sign profiles for each doubled boundary remain in the
nine-crossing case with at most four middle crossings. -/
theorem mixed_boundary_sign_profiles (w : BraidWord 3) (i k : Fin 3)
    (ends : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0))
    (knot : IsKnot ⟨3,w⟩) (len : w.length = 9)
    (twice : (w.map Crossing.index).count i = 2)
    (middle : (w.map Crossing.index).count 1 ≤ 4)
    (mixed : ¬ ∃ s : Sign, ∀ c ∈ w, c.index = i → c.sign = s) :
    (∃ small : Braid, small.gaps+1 = 3 ∧ small.word.length+1 = w.length ∧
      MarkovEquivalent ⟨3,w⟩ small) ∨
    ∃ s p q extra : Sign, MarkovEquivalent ⟨3,w⟩ ⟨3,mixedBoundaryProfile i k s p q extra⟩ := by
  by_cases reduction : ∃ small : Braid, small.gaps+1 = 3 ∧
      small.word.length+1 = w.length ∧ MarkovEquivalent ⟨3,w⟩ small
  · exact .inl reduction
  rcases mixed_boundary_normal_form w i k ends knot len twice middle mixed with reduction' | form
  · exact False.elim (reduction reduction')
  obtain ⟨s,a,b,c,d,e,f,g,move⟩ := form
  have knot' := SingletonCut.isKnot_of_markov move knot
  have noReduction' : ¬ ∃ small : Braid, small.gaps+1 = 3 ∧
      small.word.length+1 = (mixedBoundaryWord i k s a b c d e f g).length ∧
      MarkovEquivalent ⟨3,mixedBoundaryWord i k s a b c d e f g⟩ small := by
    rintro ⟨small,width,size,h⟩
    exact reduction ⟨small,width,by simpa [len,mixedBoundaryWord] using size,move.trans h⟩
  have different : (1 : Fin 3) ≠ i ∧ k ≠ i ∧ k ≠ 1 := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have mixedOf (w : BraidWord 3) (first : (⟨i,s⟩ : Crossing 3) ∈ w)
      (second : (⟨i,s.flip⟩ : Crossing 3) ∈ w) :
      ¬ ∃ t : Sign, ∀ x ∈ w, x.index = i → x.sign = t := by
    rintro ⟨t,sign⟩
    have h := (sign _ first rfl).trans (sign _ second rfl).symm
    cases s <;> cases h
  obtain ⟨eqC,eqB⟩ := signs_of_middle_block i k ends
    [⟨i,s⟩] [⟨i,s.flip⟩,⟨1,d⟩,⟨k,e⟩,⟨1,f⟩,⟨k,g⟩] a b c
    (by simp [different.1,different.2.1])
    (by simp [Ne.symm different.1,different.2.2])
    (mixedOf _ (by simp) (by simp)) knot' noReduction'
  obtain ⟨eqF,eqE⟩ := signs_of_middle_block i k ends
    [⟨i,s⟩,⟨1,a⟩,⟨k,b⟩,⟨1,c⟩,⟨i,s.flip⟩] [⟨k,g⟩] d e f
    (by simp [different.1,different.2.1])
    (by simp [Ne.symm different.1,different.2.2])
    (mixedOf _ (by simp) (by simp)) knot' noReduction'
  subst c b f e
  exact .inr ⟨s,a,d,g,move⟩

end Jones.FourStrandNineCrossing
