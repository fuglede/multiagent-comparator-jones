import Proofs.NearFourExcess

/-!
# Width reduction at doubled boundary generators

A signed Artin move can turn a doubled boundary generator into a
singleton when one intervening arc has one adjacent crossing of a
compatible sign.
-/

namespace Jones.BoundaryDouble

open SignedArtin SignedBraidStairs

local infix:50 " ≈ₐ " => Equivalent

private abbrev Adjacent (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private abbrev Distant (i j : Fin n) : Prop :=
  i.val + 1 < j.val ∨ j.val + 1 < i.val

private theorem pull_left (i : Fin n) (s : Sign) (w : BraidWord n)
    (far : ∀ c ∈ w, Distant i c.index) :
    w ++ [⟨i,s⟩] ≈ₐ [⟨i,s⟩] ++ w :=
  commute_words w [⟨i,s⟩] (by
    intro c hc d hd
    rw [List.mem_singleton.mp hd]
    exact (far c hc).symm)

private theorem signed_block (i j : Fin n) (s t u : Sign)
    (adjacent : Adjacent i j) (compatible : s = t ∨ u = t) :
    [⟨i,s⟩,⟨j,t⟩,⟨i,u⟩] ≈ₐ [⟨j,u⟩,⟨i,t⟩,⟨j,s⟩] := by
  rcases compatible with rfl | rfl
  · exact braid_signed_right i j s u adjacent
  · exact (braid_signed_right j i u s adjacent.symm).symm

/-- Distant crossings can be slid out of the three-letter Artin block.
If its middle crossing shares a sign with either outer crossing, the
resulting singleton generator can be eliminated. -/
theorem collapse_of_signed_arc (i j : Fin n) (s t u : Sign) (left right other : BraidWord n)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val) (compatible : s = t ∨ u = t)
    (farLeft : ∀ c ∈ left, i.val+1 < c.index.val ∨ c.index.val+1 < i.val)
    (farRight : ∀ c ∈ right, i.val+1 < c.index.val ∨ c.index.val+1 < i.val)
    (outside : ∀ c ∈ other, c.index ≠ i) :
    ∃ small : Braid, small.gaps+1 = n ∧
      small.word.length+1 = (⟨i,s⟩ :: left ++ ⟨j,t⟩ :: right ++ ⟨i,u⟩ :: other).length ∧
      MarkovEquivalent ⟨n,⟨i,s⟩ :: left ++ ⟨j,t⟩ :: right ++ ⟨i,u⟩ :: other⟩ small := by
  have moveLeft := (pull_left i s left farLeft).symm.context []
    (⟨j,t⟩ :: right ++ ⟨i,u⟩ :: other)
  have moveRight := (pull_left i u right farRight).context
    (left ++ [⟨i,s⟩,⟨j,t⟩]) other
  have replace := (signed_block i j s t u adjacent compatible).context left (right ++ other)
  have arrange :
      (⟨i,s⟩ :: left ++ ⟨j,t⟩ :: right ++ ⟨i,u⟩ :: other) ≈ₐ
        left ++ ⟨j,u⟩ :: ⟨i,t⟩ :: ⟨j,s⟩ :: right ++ other := by
    simpa only [List.nil_append, List.cons_append, List.append_assoc] using
      moveLeft.trans (by
        simpa only [List.nil_append, List.cons_append, List.append_assoc] using
          moveRight.trans (by
            simpa only [List.cons_append, List.nil_append, List.append_assoc] using replace))
  have unique : ∀ c ∈ (⟨j,s⟩ :: right ++ other) ++ (left ++ [⟨j,u⟩]), c.index.val ≠ i.val := by
    intro c hc same
    have eq : c.index = i := Fin.ext same
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | hr) | ho) | hl | rfl
    · simp only at same
      rcases adjacent with h | h <;> omega
    · have h := farRight c hr
      omega
    · exact outside c ho eq
    · have h := farLeft c hl
      omega
    · simp only at same
      rcases adjacent with h | h <;> omega
  obtain ⟨small,gaps,length,move⟩ :=
    SingletonCut.collapse_singleton (left ++ [⟨j,u⟩]) (⟨j,s⟩ :: right ++ other) ⟨i,t⟩ unique
  simp only [List.length_append, List.length_cons, List.length_nil] at length
  refine ⟨small,gaps,?_,arrange.markov.trans ?_⟩
  · simp only [List.length_append, List.length_cons]
    omega
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using move

private theorem rotate_double (w : BraidWord n) (i : Fin n)
    (double : (w.map Crossing.index).count i = 2) :
    ∃ (s t : Sign) (u v : BraidWord n),
      w.Perm (⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v) ∧
      MarkovEquivalent ⟨n,w⟩ ⟨n,⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v⟩ ∧
      ∀ c ∈ u ++ v, c.index.val ≠ i.val := by
  have some_i : i ∈ w.map Crossing.index := List.count_pos_iff.mp (by omega)
  obtain ⟨⟨a,s⟩,member,ha⟩ := List.mem_map.mp some_i
  change a = i at ha
  subst a
  obtain ⟨before,after,rfl⟩ := List.append_of_mem member
  have once : ((after ++ before).map Crossing.index).count i = 1 := by
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at double ⊢
    omega
  obtain ⟨u,⟨d,t⟩,v,decomp,hd,absent⟩ := GeneratorCut.split_of_count_one (after ++ before) i once
  change d = i at hd
  subst d
  have perm : (before ++ ⟨i,s⟩ :: after).Perm (⟨i,s⟩ :: (after ++ before)) := by
    simpa only [List.cons_append] using (List.perm_append_comm : (before ++ ⟨i,s⟩ :: after).Perm _)
  have cycle : MarkovEquivalent ⟨n,before ++ ⟨i,s⟩ :: after⟩ ⟨n,⟨i,s⟩ :: (after ++ before)⟩ :=
    .step (.cycle before (⟨i,s⟩ :: after))
  rw [decomp] at perm cycle
  exact ⟨s,t,u,v,perm,cycle,fun c hc => absent c (List.mem_append.mpr (List.mem_append.mp hc).symm)⟩

private theorem neighbor_in_each_arc (i j : Fin n) (s t : Sign) (u v : BraidWord n)
    (onlyNeighbor : ∀ k : Fin n, Adjacent i k → k = j)
    (missing : ∀ c ∈ u ++ v, c.index.val ≠ i.val)
    (knot : IsKnot ⟨n,⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v⟩) :
    j ∈ u.map Crossing.index ∧ j ∈ v.map Crossing.index := by
  classical
  apply Classical.byContradiction
  intro h
  have noNeighbor : j ∉ u.map Crossing.index ∨ j ∉ v.map Crossing.index := by
    by_cases hu : j ∈ u.map Crossing.index
    · exact .inr (fun hv => h ⟨hu,hv⟩)
    · exact .inl hu
  have noI : ∀ w : BraidWord n, w ⊆ u ++ v → i ∉ w.map Crossing.index := by
    intro w sub contains
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp contains
    exact missing c (sub hc) (congrArg Fin.val eq)
  have forbidden : ∀ {w : BraidWord n}, j ∉ w.map Crossing.index →
      ∀ k ∈ w.map Crossing.index, ¬ Adjacent i k :=
    fun absent k member near => absent (onlyNeighbor k near ▸ member)
  have left : (∀ k ∈ u.map Crossing.index, k.val+1 ≠ i.val) ∨
      ∀ k ∈ v.map Crossing.index, k.val+1 ≠ i.val :=
    noNeighbor.imp (fun hu k hmem eq => forbidden hu k hmem (.inr eq))
      (fun hv k hmem eq => forbidden hv k hmem (.inr eq))
  have right : (∀ k ∈ u.map Crossing.index, k.val ≠ i.val+1) ∨
      ∀ k ∈ v.map Crossing.index, k.val ≠ i.val+1 :=
    noNeighbor.imp (fun hu k hmem eq => forbidden hu k hmem (.inl eq.symm))
      (fun hv k hmem eq => forbidden hv k hmem (.inl eq.symm))
  have noKnot := GeneratorRepetition.cycleCount_ne_one_of_double_arcs i
    (u.map Crossing.index) (v.map Crossing.index)
    (noI u (fun _ hc => List.mem_append_left _ hc)) (noI v (fun _ hc => List.mem_append_right _ hc))
    left right
  have one := (ClosurePermutation.componentCount_eq_cycleCount
    (⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v)).symm.trans knot
  exact noKnot (by simpa only [List.map_append, List.map_cons] using one)

private theorem collapse_of_unique_neighbor (i j : Fin n) (s t u : Sign)
    (left right other : BraidWord n)
    (adjacent : Adjacent i j) (onlyNeighbor : ∀ k : Fin n, Adjacent i k → k = j)
    (noI : ∀ c ∈ (left ++ ⟨j,t⟩ :: right) ++ other, c.index.val ≠ i.val)
    (noJ : ∀ c ∈ right ++ left, c.index.val ≠ j.val) (compatible : s = t ∨ u = t) :
    ∃ small : Braid, small.gaps+1 = n ∧
      small.word.length+1 = (⟨i,s⟩ :: (left ++ ⟨j,t⟩ :: right) ++ ⟨i,u⟩ :: other).length ∧
      MarkovEquivalent ⟨n,⟨i,s⟩ :: (left ++ ⟨j,t⟩ :: right) ++ ⟨i,u⟩ :: other⟩ small := by
  have far (c : Crossing n) (hi : c.index.val ≠ i.val) (hj : c.index.val ≠ j.val) :
      Distant i c.index := by
    have hn : ¬ Adjacent i c.index := fun a => hj (congrArg Fin.val (onlyNeighbor c.index a))
    rcases Nat.lt_trichotomy c.index.val i.val with lo | eq | hi'
    · right
      by_cases close : c.index.val+1 = i.val
      · exact False.elim (hn (.inr close))
      · omega
    · exact False.elim (hi eq)
    · left
      by_cases close : i.val+1 = c.index.val
      · exact False.elim (hn (.inl close))
      · omega
  have farLeft (c : Crossing n) (hc : c ∈ left) : Distant i c.index :=
    far c (noI c (List.mem_append_left _ (List.mem_append_left _ hc)))
      (noJ c (List.mem_append_right _ hc))
  have farRight (c : Crossing n) (hc : c ∈ right) : Distant i c.index :=
    far c (noI c (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hc))))
      (noJ c (List.mem_append_left _ hc))
  simpa only [List.append_assoc, List.cons_append] using
    collapse_of_signed_arc i j s t u left right other adjacent compatible farLeft farRight
      (fun c hc same => noI c (List.mem_append_right _ hc) (congrArg Fin.val same))

/-- A singleton neighbor in a cyclic arc forces opposite signs when a
one-crossing width reduction is unavailable. -/
private theorem signs_of_singleton_arc (i j : Fin n) (s t : Sign) (u v : BraidWord n)
    (adjacent : Adjacent i j) (onlyNeighbor : ∀ k : Fin n, Adjacent i k → k = j)
    (noI : ∀ c ∈ u ++ v, c.index.val ≠ i.val)
    (noReduction : ¬ ∃ small : Braid, small.gaps+1 = n ∧
      small.word.length+1 = (⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v).length ∧
      MarkovEquivalent ⟨n,⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v⟩ small)
    (once : (u.map Crossing.index).count j = 1) :
    t = s ∧ ∀ c ∈ u, c.index = j → c.sign = s.flip := by
  obtain ⟨left,⟨k,p⟩,right,rfl,hk,noJ⟩ := GeneratorCut.split_of_count_one u j once
  change k = j at hk
  subst k
  have incompatible : ¬ (s = p ∨ t = p) :=
    fun signs => noReduction
      (collapse_of_unique_neighbor i j s p t left right v adjacent onlyNeighbor noI noJ signs)
  have ⟨same, opposite⟩ : t = s ∧ p = s.flip := by
    cases s <;> cases t <;> cases p <;> simp_all [Sign.flip]
  refine ⟨same, fun c member atJ => ?_⟩
  rcases List.mem_append.mp member with before | tail
  · exact False.elim (noJ c (List.mem_append_right _ before) (congrArg Fin.val atJ))
  rcases List.mem_cons.mp tail with rfl | after
  · exact opposite
  · exact False.elim (noJ c (List.mem_append_left _ after) (congrArg Fin.val atJ))

/-- Rotate a doubled boundary generator to the start of the word. Both
intervening arcs contain its neighbor. If a single adjacent crossing lies
in either arc, the boundary signs agree and that crossing has the
opposite sign. -/
theorem arcs_of_double_boundary (b : Braid) (knot : IsKnot b) (i j : Fin b.gaps)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (onlyNeighbor : ∀ k : Fin b.gaps, i.val + 1 = k.val ∨ k.val + 1 = i.val → k = j)
    (doubleI : (b.word.map Crossing.index).count i = 2)
    (noReduction : ¬ ∃ small : Braid, small.gaps+1 = b.gaps ∧
      small.word.length+1 = b.word.length ∧ MarkovEquivalent b small) :
    ∃ (s t : Sign) (u v : BraidWord b.gaps),
      b.word.Perm (⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v) ∧
      MarkovEquivalent b ⟨b.gaps,⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v⟩ ∧
      (∀ c ∈ u ++ v, c.index ≠ i) ∧
      (u.map Crossing.index).count j + (v.map Crossing.index).count j =
        (b.word.map Crossing.index).count j ∧
      ∀ arc ∈ [u,v], 0 < (arc.map Crossing.index).count j ∧
        ((arc.map Crossing.index).count j = 1 →
          t = s ∧ ∀ c ∈ arc, c.index = j → c.sign = s.flip) := by
  obtain ⟨n,w⟩ := b
  obtain ⟨s,t,u,v,perm,rotate,noI⟩ := rotate_double w i doubleI
  have knot' := SingletonCut.isKnot_of_markov rotate knot
  obtain ⟨uMem,vMem⟩ := neighbor_in_each_arc i j s t u v onlyNeighbor noI knot'
  have distinct : i ≠ j := by
    rintro rfl
    rcases adjacent with h | h <;> omega
  have total := ((perm.map Crossing.index).count_eq j).symm
  simp only [List.map_append, List.map_cons, List.count_cons, List.count_append,
    beq_eq_false_iff_ne.mpr distinct, Bool.false_eq_true, ite_false, Nat.add_zero] at total
  have swapped : MarkovEquivalent ⟨n,⟨i,s⟩ :: u ++ ⟨i,t⟩ :: v⟩
      ⟨n,⟨i,t⟩ :: v ++ ⟨i,s⟩ :: u⟩ := by
    simpa only [List.cons_append, List.append_assoc] using
      (MarkovEquivalent.step (.cycle (⟨i,s⟩ :: u) (⟨i,t⟩ :: v)))
  refine ⟨s,t,u,v,perm,rotate,fun c hc h => noI c hc (congrArg Fin.val h),total,?_⟩
  intro arc member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · refine ⟨List.count_pos_iff.mpr uMem, ?_⟩
    apply signs_of_singleton_arc i j s t _ _ adjacent onlyNeighbor noI
    rintro ⟨small,gaps,size,move⟩
    exact noReduction ⟨small,gaps,size.trans perm.length_eq.symm,rotate.trans move⟩
  · refine ⟨List.count_pos_iff.mpr vMem, fun once => ?_⟩
    obtain ⟨same, signs⟩ := signs_of_singleton_arc i j t s _ _ adjacent onlyNeighbor
      (fun c hc => noI c (List.mem_append.mpr (List.mem_append.mp hc).symm)) (by
        rintro ⟨small,gaps,size,move⟩
        refine noReduction ⟨small,gaps,?_,rotate.trans (swapped.trans move)⟩
        rw [perm.length_eq, size]
        simp only [List.length_append, List.length_cons]
        omega) once
    exact ⟨same.symm, by simpa only [same] using signs⟩

private theorem homogeneous_of_same_double {i : Fin n} {s : Sign} {w u v : BraidWord n}
    (perm : w.Perm (⟨i,s⟩ :: u ++ ⟨i,s⟩ :: v))
    (noI : ∀ c ∈ u ++ v, c.index ≠ i) :
    ∀ c ∈ w, c.index = i → c.sign = s := by
  intro c member atI
  rcases List.mem_cons.mp (perm.mem_iff.mp member) with rfl | tail
  · rfl
  rcases List.mem_append.mp tail with inU | rest
  · exact False.elim (noI c (List.mem_append_left _ inU) atI)
  rcases List.mem_cons.mp rest with rfl | inV
  · rfl
  · exact False.elim (noI c (List.mem_append_right _ inV) atI)

/-- Opposite signs on a doubled boundary force at least two neighboring
crossings in each cyclic arc if one-crossing width reduction fails. -/
theorem arcs_of_mixed_double_boundary (b : Braid) (knot : IsKnot b) (i j : Fin b.gaps)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (onlyNeighbor : ∀ k : Fin b.gaps, i.val + 1 = k.val ∨ k.val + 1 = i.val → k = j)
    (doubleI : (b.word.map Crossing.index).count i = 2)
    (mixed : ¬ ∃ s : Sign, ∀ c ∈ b.word, c.index = i → c.sign = s)
    (noReduction : ¬ ∃ small : Braid, small.gaps+1 = b.gaps ∧
      small.word.length+1 = b.word.length ∧ MarkovEquivalent b small) :
    ∃ (s : Sign) (u v : BraidWord b.gaps),
      b.word.Perm (⟨i,s⟩ :: u ++ ⟨i,s.flip⟩ :: v) ∧
      MarkovEquivalent b ⟨b.gaps,⟨i,s⟩ :: u ++ ⟨i,s.flip⟩ :: v⟩ ∧
      (∀ c ∈ u ++ v, c.index ≠ i) ∧
      (u.map Crossing.index).count j + (v.map Crossing.index).count j =
        (b.word.map Crossing.index).count j ∧
      2 ≤ (u.map Crossing.index).count j ∧ 2 ≤ (v.map Crossing.index).count j := by
  obtain ⟨s,t,u,v,perm,rotate,noI,total,arcs⟩ :=
    arcs_of_double_boundary b knot i j adjacent onlyNeighbor doubleI noReduction
  have different : t ≠ s := fun h => mixed ⟨s, homogeneous_of_same_double (h ▸ perm) noI⟩
  have opposite : t = s.flip := by cases s <;> cases t <;> simp_all [Sign.flip]
  have two (arc : BraidWord b.gaps) (member : arc ∈ [u,v]) :
      2 ≤ (arc.map Crossing.index).count j := by
    obtain ⟨pos,sign⟩ := arcs arc member
    have notOnce : (arc.map Crossing.index).count j ≠ 1 :=
      fun once => different (sign once).1
    omega
  exact ⟨s,u,v,opposite ▸ perm,opposite ▸ rotate,noI,total,two u (by simp),two v (by simp)⟩

/-- A doubled boundary with a neighbor occurring at most three times
reduces in width or has constant sign, and one cyclic arc contains a
single neighbor of the opposite sign. -/
theorem collapse_or_single_opposite_neighbor (b : Braid) (knot : IsKnot b) (i j : Fin b.gaps)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (onlyNeighbor : ∀ k : Fin b.gaps, i.val + 1 = k.val ∨ k.val + 1 = i.val → k = j)
    (doubleI : (b.word.map Crossing.index).count i = 2)
    (fewJ : (b.word.map Crossing.index).count j ≤ 3) :
    (∃ small : Braid, small.gaps+1 = b.gaps ∧ small.word.length+1 = b.word.length ∧
      MarkovEquivalent b small) ∨
    ∃ (s : Sign) (u v : BraidWord b.gaps),
      b.word.Perm (⟨i,s⟩ :: u ++ ⟨i,s⟩ :: v) ∧
      (∀ c ∈ u ++ v, c.index ≠ i) ∧
      ∃ arc ∈ [u,v], (arc.map Crossing.index).count j = 1 ∧
        ∀ c ∈ arc, c.index = j → c.sign = s.flip := by
  by_cases reduction : ∃ small : Braid, small.gaps+1 = b.gaps ∧
      small.word.length+1 = b.word.length ∧ MarkovEquivalent b small
  · exact .inl reduction
  obtain ⟨s,t,u,v,perm,_,noI,total,arcs⟩ :=
    arcs_of_double_boundary b knot i j adjacent onlyNeighbor doubleI reduction
  have uPos := (arcs u (by simp)).1
  have vPos := (arcs v (by simp)).1
  have singleton : ∃ arc ∈ [u,v], (arc.map Crossing.index).count j = 1 := by
    by_cases uOnce : (u.map Crossing.index).count j = 1
    · exact ⟨u,by simp,uOnce⟩
    · exact ⟨v,by simp,by omega⟩
  obtain ⟨arc,member,once⟩ := singleton
  obtain ⟨same, opposite⟩ := (arcs arc member).2 once
  subst t
  exact .inr ⟨s,u,v,perm,noI,arc,member,once,opposite⟩

/-- If a doubled boundary generator has a doubled neighbor, either the
braid can lose one strand and one crossing, or the two generators
occur with constant and opposite signs. -/
theorem collapse_or_opposite_signs (b : Braid) (knot : IsKnot b) (i j : Fin b.gaps)
    (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (onlyNeighbor : ∀ k : Fin b.gaps, i.val + 1 = k.val ∨ k.val + 1 = i.val → k = j)
    (doubleI : (b.word.map Crossing.index).count i = 2)
    (doubleJ : (b.word.map Crossing.index).count j = 2) :
    (∃ small : Braid, small.gaps+1 = b.gaps ∧ small.word.length+1 = b.word.length ∧
      MarkovEquivalent b small) ∨
    ∃ s : Sign, (∀ c ∈ b.word, c.index = i → c.sign = s) ∧
      ∀ c ∈ b.word, c.index = j → c.sign = s.flip := by
  by_cases reduction : ∃ small : Braid, small.gaps+1 = b.gaps ∧
      small.word.length+1 = b.word.length ∧ MarkovEquivalent b small
  · exact .inl reduction
  obtain ⟨s,t,u,v,perm,_,noI,total,arcs⟩ :=
    arcs_of_double_boundary b knot i j adjacent onlyNeighbor doubleI reduction
  obtain ⟨uPos,uSign⟩ := arcs u (by simp)
  obtain ⟨vPos,vSign⟩ := arcs v (by simp)
  have uOnce : (u.map Crossing.index).count j = 1 := by omega
  have vOnce : (v.map Crossing.index).count j = 1 := by omega
  obtain ⟨same, oppositeU⟩ := uSign uOnce
  have oppositeV := (vSign vOnce).2
  subst t
  have distinct : i ≠ j := by
    rintro rfl
    rcases adjacent with h | h <;> omega
  refine .inr ⟨s,homogeneous_of_same_double perm noI,fun c member atJ => ?_⟩
  rcases List.mem_cons.mp (perm.mem_iff.mp member) with rfl | tail
  · exact False.elim (distinct atJ)
  rcases List.mem_append.mp tail with inU | rest
  · exact oppositeU c inU atJ
  rcases List.mem_cons.mp rest with rfl | inV
  · exact False.elim (distinct atJ)
  · exact oppositeV c inV atJ

/-- The homogeneous sign profiles forced by the two boundary pairs. -/
def fiveStrandSign (left right : Sign) (i : Nat) : Sign :=
  if i = 0 then left else if i = 1 then left.flip else if i = 2 then right.flip else right

/-- A five-strand knot with all multiplicities two either loses one
strand and crossing or has opposite homogeneous signs in both boundary
pairs. -/
theorem collapse_or_homogeneous_of_five_strands (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (counts : ∀ i : Fin 4, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 3 ∧ small.word.length+1 = w.length ∧
      MarkovEquivalent ⟨4,w⟩ small) ∨
    ∃ left right : Sign, ∀ c ∈ w, c.sign = fiveStrandSign left right c.index.val := by
  have onlyLeft (k : Fin 4) (h : (0 : Fin 4).val+1 = k.val ∨ k.val+1 = (0 : Fin 4).val) :
      k = 1 := by
    apply Fin.ext
    change 1 = k.val ∨ k.val+1 = 0 at h
    change k.val = 1
    omega
  have onlyRight (k : Fin 4) (h : (3 : Fin 4).val+1 = k.val ∨ k.val+1 = (3 : Fin 4).val) :
      k = 2 := by
    apply Fin.ext
    have := k.isLt
    change 4 = k.val ∨ k.val+1 = 3 at h
    change k.val = 2
    omega
  rcases collapse_or_opposite_signs ⟨4,w⟩ knot 0 1 (.inl rfl) onlyLeft (counts 0) (counts 1)
    with ⟨small,gaps,size,move⟩ | ⟨left,h0,h1⟩
  · change small.gaps+1 = 4 at gaps
    exact .inl ⟨small,by omega,size,move⟩
  rcases collapse_or_opposite_signs ⟨4,w⟩ knot 3 2 (.inr rfl) onlyRight (counts 3) (counts 2)
    with ⟨small,gaps,size,move⟩ | ⟨right,h3,h2⟩
  · change small.gaps+1 = 4 at gaps
    exact .inl ⟨small,by omega,size,move⟩
  refine .inr ⟨left,right,?_⟩
  intro c hc
  have bound := c.index.isLt
  have possibilities : c.index.val = 0 ∨ c.index.val = 1 ∨ c.index.val = 2 ∨ c.index.val = 3 := by omega
  rcases possibilities with hi | hi | hi | hi
  · simpa [fiveStrandSign, hi] using h0 c hc (Fin.ext hi)
  · simpa [fiveStrandSign, hi] using h1 c hc (Fin.ext hi)
  · simpa [fiveStrandSign, hi] using h2 c hc (Fin.ext hi)
  · simpa [fiveStrandSign, hi] using h3 c hc (Fin.ext hi)

open SingletonCut

/-- The five-strand case of the four-excess family only needs sign
profiles that are homogeneous and opposite within each boundary pair. -/
def signedFourExcessCore (b : Braid) : Prop :=
  fourExcessCore b ∧
    (b.gaps = 4 → ∃ left right : Sign, ∀ c ∈ b.word, c.sign = fiveStrandSign left right c.index.val)

/-- At excess at most four, the two remaining families can be restricted
to the indicated homogeneous signs in the five-strand case. -/
theorem detects_signed_four_excess_iff :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      b.word.length ≤ b.gaps+4 → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      signedFourExcessCore b → IsUnknot b) := by
  rw [detects_four_excess_iff]
  constructor
  · intro detect b knot unit shape
    exact detect b knot unit shape.1
  · intro detect b knot unit shape
    rcases shape with four | ⟨gaps,length,counts⟩
    · exact detect b knot unit ⟨.inl four,fun h => by have := four.1; omega⟩
    obtain ⟨n,w⟩ := b
    change n = 4 at gaps
    subst n
    rcases collapse_or_homogeneous_of_five_strands w knot counts with
      ⟨small,gaps,size,move⟩ | profile
    · have knot' := isKnot_of_markov move knot
      have bound : small.word.length ≤ small.gaps+4 := by
        change w.length = 8 at length
        omega
      obtain ⟨a,step,knotA,width,caseA⟩ := four_excess_cases_bounded small knot' bound
      have moves := move.trans step
      have unitA := (jonesCoefficient_markov moves).symm.trans unit
      apply moves.trans
      rcases caseA with tiny | core
      · exact TL₃.detectsUnknot_of_gaps_le_two a tiny unitA
      · exact detect a knotA unitA ⟨core,fun h => by omega⟩
    · exact detect ⟨4,w⟩ knot unit ⟨.inr ⟨rfl,length,counts⟩,fun _ => profile⟩

end Jones.BoundaryDouble
